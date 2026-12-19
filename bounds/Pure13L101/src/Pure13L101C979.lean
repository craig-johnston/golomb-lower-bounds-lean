import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33578 : Forces 13 101 9 [1,3,0,0,0,7,0,6,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step72296 : Forces 13 101 10 [1,3,8,0,0,7,0,6,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step72297 : Forces 13 101 10 [1,3,8,9,0,7,0,6,0,5,0,2] [] Required := by
  refine priced 10000 [(294,p 0x3262d464c4a0a94731120a40c51862883142),(294,p 0xc98b51929282641cc3462902946),(294,p 0x64c5a8a94941320e61a2948),(294,p 0x64c5a8a9494111ce61a2948),(883,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step131025 : Forces 13 101 11 [1,3,8,0,9,7,0,6,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step131026 : Forces 13 101 11 [1,3,8,10,9,7,0,6,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step131027 : Forces 13 101 11 [1,3,8,0,9,7,10,6,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step131028 : Forces 13 101 11 [1,3,8,0,9,7,0,6,10,5,0,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step131029 : Forces 13 101 11 [1,3,8,0,9,7,0,6,0,5,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step72298 : Forces 13 101 10 [1,3,8,0,9,7,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step131025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131026⟩, True.intro⟩, True.intro⟩, step131027⟩, True.intro⟩, step131028⟩, True.intro⟩, step131029⟩, True.intro⟩
  decide +kernel

theorem step72299 : Forces 13 101 10 [1,3,8,0,0,7,9,6,0,5,0,2] [] Required := by
  refine priced 16 [(1,p 0x19316a2a525025271e58841842082102),(2,p 0xc98b51529281e58841842082102),(1,p 0xc98b51525281a2108)] ?_
  decide +kernel

theorem step72300 : Forces 13 101 10 [1,3,8,0,0,7,0,6,9,5,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d4316918b41528e62268c41862083102),(2,p 0x3262d44473986922106)] ?_
  decide +kernel

theorem step72301 : Forces 13 101 10 [1,3,8,0,0,7,0,6,0,5,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step33579 : Forces 13 101 9 [1,3,8,0,0,7,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step72296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72297⟩, step72298⟩, True.intro⟩, step72299⟩, True.intro⟩, step72300⟩, True.intro⟩, step72301⟩, True.intro⟩
  decide +kernel

theorem step72302 : Forces 13 101 10 [1,3,0,8,0,7,0,6,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step72303 : Forces 13 101 10 [1,3,9,8,0,7,0,6,0,5,0,2] [] Required := by
  refine priced 10000 [(294,p 0x3262d464c4a0a94731120a40c51862883142),(294,p 0xc98b51929282641cc3462902946),(294,p 0x64c5a8a94941320e61a2948),(294,p 0x64c5a8a9494111ce61a2948),(883,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step131030 : Forces 13 101 11 [1,3,0,8,9,7,0,6,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step131031 : Forces 13 101 11 [1,3,10,8,9,7,0,6,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step131032 : Forces 13 101 11 [1,3,0,8,9,7,10,6,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step131033 : Forces 13 101 11 [1,3,0,8,9,7,0,6,10,5,0,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step131034 : Forces 13 101 11 [1,3,0,8,9,7,0,6,0,5,10,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step72304 : Forces 13 101 10 [1,3,0,8,9,7,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step131030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131031⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131032⟩, True.intro⟩, step131033⟩, True.intro⟩, step131034⟩, True.intro⟩
  decide +kernel

theorem step131035 : Forces 13 101 11 [1,3,0,8,0,7,9,6,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step131036 : Forces 13 101 11 [1,3,10,8,0,7,9,6,0,5,0,2] [] Required := by
  refine collision 0 4 5 8 22 ?_
  decide +kernel

theorem step205874 : Forces 13 101 12 [1,3,0,8,10,7,9,6,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step205875 : Forces 13 101 12 [1,3,11,8,10,7,9,6,0,5,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step205876 : Forces 13 101 12 [1,3,0,8,10,7,9,6,11,5,0,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step205877 : Forces 13 101 12 [1,3,0,8,10,7,9,6,0,5,11,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step131037 : Forces 13 101 11 [1,3,0,8,10,7,9,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step205874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205875⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205876⟩, True.intro⟩, step205877⟩, True.intro⟩
  decide +kernel

theorem step131038 : Forces 13 101 11 [1,3,0,8,0,7,9,6,10,5,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step131039 : Forces 13 101 11 [1,3,0,8,0,7,9,6,0,5,10,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step72305 : Forces 13 101 10 [1,3,0,8,0,7,9,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step131035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131036⟩, True.intro⟩, step131037⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131038⟩, True.intro⟩, step131039⟩, True.intro⟩
  decide +kernel

theorem step72306 : Forces 13 101 10 [1,3,0,8,0,7,0,6,9,5,0,2] [] Required := by
  refine priced 40 [(1,p 0x3262d4316918b41528e622394834618830c2),(1,p 0x3262d4316918b41528e622394834518828c2),(3,p 0x3262d4316918b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step131040 : Forces 13 101 11 [1,3,0,8,0,7,0,6,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step131041 : Forces 13 101 11 [1,3,10,8,0,7,0,6,0,5,9,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step296751 : Forces 13 101 13 [1,3,0,8,10,7,0,6,0,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step296752 : Forces 13 101 13 [1,3,12,8,10,7,0,6,0,5,9,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step296753 : Forces 13 101 13 [1,3,0,8,10,7,12,6,0,5,9,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step296754 : Forces 13 101 13 [1,3,0,8,10,7,0,6,12,5,9,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step205878 : Forces 13 101 12 [1,3,0,8,10,7,0,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step296751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296752⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296753⟩, True.intro⟩, step296754⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131042 : Forces 13 101 11 [1,3,0,8,10,7,0,6,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step205878
  decide +kernel

theorem step131043 : Forces 13 101 11 [1,3,0,8,0,7,10,6,0,5,9,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step131044 : Forces 13 101 11 [1,3,0,8,0,7,0,6,10,5,9,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step72307 : Forces 13 101 10 [1,3,0,8,0,7,0,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step131040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131041⟩, True.intro⟩, step131042⟩, True.intro⟩, step131043⟩, True.intro⟩, step131044⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33580 : Forces 13 101 9 [1,3,0,8,0,7,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step72302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72303⟩, True.intro⟩, step72304⟩, True.intro⟩, step72305⟩, True.intro⟩, step72306⟩, True.intro⟩, step72307⟩, True.intro⟩
  decide +kernel

theorem step72308 : Forces 13 101 10 [1,3,0,0,8,7,0,6,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step131045 : Forces 13 101 11 [1,3,9,0,8,7,0,6,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step131046 : Forces 13 101 11 [1,3,9,10,8,7,0,6,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step205879 : Forces 13 101 12 [1,3,9,0,8,7,10,6,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step205880 : Forces 13 101 12 [1,3,9,11,8,7,10,6,0,5,0,2] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step205881 : Forces 13 101 12 [1,3,9,0,8,7,10,6,11,5,0,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step205882 : Forces 13 101 12 [1,3,9,0,8,7,10,6,0,5,11,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step131047 : Forces 13 101 11 [1,3,9,0,8,7,10,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step205879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step205880⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205881⟩, True.intro⟩, step205882⟩, True.intro⟩
  decide +kernel

theorem step131048 : Forces 13 101 11 [1,3,9,0,8,7,0,6,10,5,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step131049 : Forces 13 101 11 [1,3,9,0,8,7,0,6,0,5,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step72309 : Forces 13 101 10 [1,3,9,0,8,7,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step131045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131046⟩, True.intro⟩, True.intro⟩, step131047⟩, True.intro⟩, step131048⟩, True.intro⟩, step131049⟩, True.intro⟩
  decide +kernel

theorem step131050 : Forces 13 101 11 [1,3,0,9,8,7,0,6,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step131051 : Forces 13 101 11 [1,3,10,9,8,7,0,6,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step131052 : Forces 13 101 11 [1,3,0,9,8,7,10,6,0,5,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step131053 : Forces 13 101 11 [1,3,0,9,8,7,0,6,10,5,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step131054 : Forces 13 101 11 [1,3,0,9,8,7,0,6,0,5,10,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step72310 : Forces 13 101 10 [1,3,0,9,8,7,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step131050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131051⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131052⟩, True.intro⟩, step131053⟩, True.intro⟩, step131054⟩, True.intro⟩
  decide +kernel

theorem step72311 : Forces 13 101 10 [1,3,0,0,8,7,9,6,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step72312 : Forces 13 101 10 [1,3,0,0,8,7,0,6,9,5,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step131055 : Forces 13 101 11 [1,3,0,0,8,7,0,6,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step131056 : Forces 13 101 11 [1,3,10,0,8,7,0,6,0,5,9,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step296755 : Forces 13 101 13 [1,3,0,10,8,7,0,6,0,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step296756 : Forces 13 101 13 [1,3,12,10,8,7,0,6,0,5,9,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step296757 : Forces 13 101 13 [1,3,0,10,8,7,12,6,0,5,9,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step296758 : Forces 13 101 13 [1,3,0,10,8,7,0,6,12,5,9,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step205883 : Forces 13 101 12 [1,3,0,10,8,7,0,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step296755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296756⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296757⟩, True.intro⟩, step296758⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131057 : Forces 13 101 11 [1,3,0,10,8,7,0,6,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step205883
  decide +kernel

theorem step131058 : Forces 13 101 11 [1,3,0,0,8,7,10,6,0,5,9,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step131059 : Forces 13 101 11 [1,3,0,0,8,7,0,6,10,5,9,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step72313 : Forces 13 101 10 [1,3,0,0,8,7,0,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step131055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131056⟩, step131057⟩, True.intro⟩, True.intro⟩, step131058⟩, True.intro⟩, step131059⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33581 : Forces 13 101 9 [1,3,0,0,8,7,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step72308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72309⟩, step72310⟩, True.intro⟩, True.intro⟩, step72311⟩, True.intro⟩, step72312⟩, True.intro⟩, step72313⟩, True.intro⟩
  decide +kernel

theorem step72314 : Forces 13 101 10 [1,3,0,0,0,7,8,6,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step72315 : Forces 13 101 10 [1,3,9,0,0,7,8,6,0,5,0,2] [] Required := by
  refine priced 16 [(1,p 0x19316a2a525025272258841842082102),(2,p 0xc98b51529281e58841842082102),(1,p 0xc98b51525281e2108)] ?_
  decide +kernel

theorem step131060 : Forces 13 101 11 [1,3,0,9,0,7,8,6,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step131061 : Forces 13 101 11 [1,3,10,9,0,7,8,6,0,5,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step205884 : Forces 13 101 12 [1,3,0,9,10,7,8,6,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step205885 : Forces 13 101 12 [1,3,11,9,10,7,8,6,0,5,0,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step205886 : Forces 13 101 12 [1,3,0,9,10,7,8,6,11,5,0,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step296759 : Forces 13 101 13 [1,3,0,9,10,7,8,6,0,5,11,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step296760 : Forces 13 101 13 [1,3,12,9,10,7,8,6,0,5,11,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step296761 : Forces 13 101 13 [1,3,0,9,10,7,8,6,12,5,11,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step205887 : Forces 13 101 12 [1,3,0,9,10,7,8,6,0,5,11,2] [] Required := by
  refine splitGap ?_ step296759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296760⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296761⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131062 : Forces 13 101 11 [1,3,0,9,10,7,8,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step205884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205885⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205886⟩, True.intro⟩, step205887⟩, True.intro⟩
  decide +kernel

theorem step131063 : Forces 13 101 11 [1,3,0,9,0,7,8,6,10,5,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step131064 : Forces 13 101 11 [1,3,0,9,0,7,8,6,0,5,10,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step72316 : Forces 13 101 10 [1,3,0,9,0,7,8,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step131060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131061⟩, True.intro⟩, step131062⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131063⟩, True.intro⟩, step131064⟩, True.intro⟩
  decide +kernel

theorem step131065 : Forces 13 101 11 [1,3,0,0,9,7,8,6,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step131066 : Forces 13 101 11 [1,3,10,0,9,7,8,6,0,5,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step205888 : Forces 13 101 12 [1,3,0,10,9,7,8,6,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step205889 : Forces 13 101 12 [1,3,11,10,9,7,8,6,0,5,0,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step205890 : Forces 13 101 12 [1,3,0,10,9,7,8,6,11,5,0,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step205891 : Forces 13 101 12 [1,3,0,10,9,7,8,6,0,5,11,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step131067 : Forces 13 101 11 [1,3,0,10,9,7,8,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step205888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205889⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205890⟩, True.intro⟩, step205891⟩, True.intro⟩
  decide +kernel

theorem step131068 : Forces 13 101 11 [1,3,0,0,9,7,8,6,10,5,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step131069 : Forces 13 101 11 [1,3,0,0,9,7,8,6,0,5,10,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step72317 : Forces 13 101 10 [1,3,0,0,9,7,8,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step131065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131066⟩, step131067⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131068⟩, True.intro⟩, step131069⟩, True.intro⟩
  decide +kernel

theorem step72318 : Forces 13 101 10 [1,3,0,0,0,7,8,6,9,5,0,2] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step72319 : Forces 13 101 10 [1,3,0,0,0,7,8,6,0,5,9,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step33582 : Forces 13 101 9 [1,3,0,0,0,7,8,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step72314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72315⟩, step72316⟩, step72317⟩, True.intro⟩, True.intro⟩, True.intro⟩, step72318⟩, True.intro⟩, step72319⟩, True.intro⟩
  decide +kernel

theorem step33583 : Forces 13 101 9 [1,3,0,0,0,7,0,6,8,5,0,2] [] Required := by
  refine priced 10001 [(417,p 0x64c5a862d231682a49cc44d34518828c2),(416,p 0x64c5a862d231682a49cc44d2c418820c2),(417,p 0x64c5a862d231682641cc3cd2c418820c2)] ?_
  decide +kernel

theorem step72320 : Forces 13 101 10 [1,3,0,0,0,7,0,6,0,5,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step72321 : Forces 13 101 10 [1,3,9,0,0,7,0,6,0,5,8,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step205892 : Forces 13 101 12 [1,3,0,9,0,7,0,6,0,5,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step205893 : Forces 13 101 12 [1,3,11,9,0,7,0,6,0,5,8,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step296762 : Forces 13 101 13 [1,3,0,9,11,7,0,6,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step296763 : Forces 13 101 13 [1,3,12,9,11,7,0,6,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step296764 : Forces 13 101 13 [1,3,0,9,11,7,12,6,0,5,8,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step296765 : Forces 13 101 13 [1,3,0,9,11,7,0,6,12,5,8,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step205894 : Forces 13 101 12 [1,3,0,9,11,7,0,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step296762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296763⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296764⟩, True.intro⟩, step296765⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296766 : Forces 13 101 13 [1,3,0,9,0,7,11,6,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step296767 : Forces 13 101 13 [1,3,12,9,0,7,11,6,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step416507 : Forces 13 101 15 [1,3,0,9,12,7,11,6,0,5,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step416508 : Forces 13 101 15 [1,3,14,9,12,7,11,6,0,5,8,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step416509 : Forces 13 101 15 [1,3,0,9,12,7,11,6,14,5,8,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step374011 : Forces 13 101 14 [1,3,0,9,12,7,11,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step416507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416508⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416509⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296768 : Forces 13 101 13 [1,3,0,9,12,7,11,6,0,5,8,2] [] Required := by
  refine advance 9 11 ?_ step374011
  decide +kernel

theorem step296769 : Forces 13 101 13 [1,3,0,9,0,7,11,6,12,5,8,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step205895 : Forces 13 101 12 [1,3,0,9,0,7,11,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step296766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296767⟩, True.intro⟩, step296768⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296769⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205896 : Forces 13 101 12 [1,3,0,9,0,7,0,6,11,5,8,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step131070 : Forces 13 101 11 [1,3,0,9,0,7,0,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step205892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205893⟩, True.intro⟩, step205894⟩, True.intro⟩, step205895⟩, True.intro⟩, step205896⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72322 : Forces 13 101 10 [1,3,0,9,0,7,0,6,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step131070
  decide +kernel

theorem step205897 : Forces 13 101 12 [1,3,0,0,9,7,0,6,0,5,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step205898 : Forces 13 101 12 [1,3,11,0,9,7,0,6,0,5,8,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step296770 : Forces 13 101 13 [1,3,0,11,9,7,0,6,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step296771 : Forces 13 101 13 [1,3,12,11,9,7,0,6,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step416510 : Forces 13 101 15 [1,3,0,11,9,7,12,6,0,5,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step416511 : Forces 13 101 15 [1,3,14,11,9,7,12,6,0,5,8,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step416512 : Forces 13 101 15 [1,3,0,11,9,7,12,6,14,5,8,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step374012 : Forces 13 101 14 [1,3,0,11,9,7,12,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step416510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416511⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416512⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296772 : Forces 13 101 13 [1,3,0,11,9,7,12,6,0,5,8,2] [] Required := by
  refine advance 9 11 ?_ step374012
  decide +kernel

theorem step296773 : Forces 13 101 13 [1,3,0,11,9,7,0,6,12,5,8,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step205899 : Forces 13 101 12 [1,3,0,11,9,7,0,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step296770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296771⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296772⟩, True.intro⟩, step296773⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296774 : Forces 13 101 13 [1,3,0,0,9,7,11,6,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step296775 : Forces 13 101 13 [1,3,12,0,9,7,11,6,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step416513 : Forces 13 101 15 [1,3,0,12,9,7,11,6,0,5,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step416514 : Forces 13 101 15 [1,3,14,12,9,7,11,6,0,5,8,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step416515 : Forces 13 101 15 [1,3,0,12,9,7,11,6,14,5,8,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step374013 : Forces 13 101 14 [1,3,0,12,9,7,11,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step416513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416514⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416515⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296776 : Forces 13 101 13 [1,3,0,12,9,7,11,6,0,5,8,2] [] Required := by
  refine advance 9 11 ?_ step374013
  decide +kernel

theorem step296777 : Forces 13 101 13 [1,3,0,0,9,7,11,6,12,5,8,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step205900 : Forces 13 101 12 [1,3,0,0,9,7,11,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step296774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296775⟩, step296776⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296777⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205901 : Forces 13 101 12 [1,3,0,0,9,7,0,6,11,5,8,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step131071 : Forces 13 101 11 [1,3,0,0,9,7,0,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step205897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205898⟩, step205899⟩, True.intro⟩, True.intro⟩, step205900⟩, True.intro⟩, step205901⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72323 : Forces 13 101 10 [1,3,0,0,9,7,0,6,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step131071
  decide +kernel

theorem step72324 : Forces 13 101 10 [1,3,0,0,0,7,9,6,0,5,8,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step72325 : Forces 13 101 10 [1,3,0,0,0,7,0,6,9,5,8,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step33584 : Forces 13 101 9 [1,3,0,0,0,7,0,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step72320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72321⟩, step72322⟩, step72323⟩, True.intro⟩, step72324⟩, True.intro⟩, step72325⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14743 : Forces 13 101 8 [1,3,0,0,0,7,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step33578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33579⟩, step33580⟩, step33581⟩, True.intro⟩, step33582⟩, True.intro⟩, step33583⟩, True.intro⟩, step33584⟩, True.intro⟩
  decide +kernel

theorem step33585 : Forces 13 101 9 [1,3,0,0,0,0,7,6,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f2c518828c2),(1,p 0xc98b51925281293913cd24418820c2),(1,p 0x64c5a8992940f34b1c318818c2)] ?_
  decide +kernel

theorem step72326 : Forces 13 101 10 [1,3,8,0,0,0,7,6,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a278a41852082902),(1,p 0x64c5a8c92940949c89e68841842082102),(1,p 0x3262d44c94a079a2908)] ?_
  decide +kernel

theorem step72327 : Forces 13 101 10 [1,3,8,9,0,0,7,6,0,5,0,2] [] Required := by
  refine priced 10000 [(714,p 0x3262d464a4a0524e4cf18a40a51852882942),(238,p 0x64c5a8a94940949c89a2948),(1191,p 0x3262d44c94a079a2948)] ?_
  decide +kernel

theorem step131072 : Forces 13 101 11 [1,3,8,0,9,0,7,6,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step131073 : Forces 13 101 11 [1,3,8,10,9,0,7,6,0,5,0,2] [] Required := by
  refine priced 10001 [(1429,p 0x19316a2a5250252722398a),(714,p 0xc98b51525281e318a),(714,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step416516 : Forces 13 101 15 [1,3,8,0,9,10,7,6,0,5,0,2] [14] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step416517 : Forces 13 101 15 [1,3,8,14,9,10,7,6,0,5,0,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step416518 : Forces 13 101 15 [1,3,8,0,9,10,7,6,14,5,0,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step416519 : Forces 13 101 15 [1,3,8,0,9,10,7,6,0,5,14,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step374014 : Forces 13 101 14 [1,3,8,0,9,10,7,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step416516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step416517⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416518⟩, True.intro⟩, step416519⟩, True.intro⟩
  decide +kernel

theorem step296778 : Forces 13 101 13 [1,3,8,0,9,10,7,6,0,5,0,2] [] Required := by
  refine advance 6 8 ?_ step374014
  decide +kernel

theorem step205902 : Forces 13 101 12 [1,3,8,0,9,10,7,6,0,5,0,2] [] Required := by
  refine advance 0 3 ?_ step296778
  decide +kernel

theorem step131074 : Forces 13 101 11 [1,3,8,0,9,10,7,6,0,5,0,2] [] Required := by
  refine advance 1 3 ?_ step205902
  decide +kernel

theorem step131075 : Forces 13 101 11 [1,3,8,0,9,0,7,6,10,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step131076 : Forces 13 101 11 [1,3,8,0,9,0,7,6,0,5,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step72328 : Forces 13 101 10 [1,3,8,0,9,0,7,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step131072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131073⟩, True.intro⟩, step131074⟩, True.intro⟩, True.intro⟩, step131075⟩, True.intro⟩, step131076⟩, True.intro⟩
  decide +kernel

theorem step72329 : Forces 13 101 10 [1,3,8,0,0,9,7,6,0,5,0,2] [] Required := by
  refine priced 16 [(1,p 0x19316a2a525025271e58841842082102),(2,p 0xc98b51529281e58841842082102),(1,p 0xc98b51525281a2108)] ?_
  decide +kernel

theorem step72330 : Forces 13 101 10 [1,3,8,0,0,0,7,6,9,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a278a41852082902),(1,p 0xc98b50c5a489e68841842082102),(1,p 0x64c5a879a2908)] ?_
  decide +kernel

theorem step72331 : Forces 13 101 10 [1,3,8,0,0,0,7,6,0,5,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step33586 : Forces 13 101 9 [1,3,8,0,0,0,7,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step72326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72327⟩, step72328⟩, step72329⟩, True.intro⟩, True.intro⟩, step72330⟩, True.intro⟩, step72331⟩, True.intro⟩
  decide +kernel

theorem step72332 : Forces 13 101 10 [1,3,0,8,0,0,7,6,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step72333 : Forces 13 101 10 [1,3,9,8,0,0,7,6,0,5,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step131077 : Forces 13 101 11 [1,3,0,8,9,0,7,6,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step131078 : Forces 13 101 11 [1,3,10,8,9,0,7,6,0,5,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step131079 : Forces 13 101 11 [1,3,0,8,9,10,7,6,0,5,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step131080 : Forces 13 101 11 [1,3,0,8,9,0,7,6,10,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step131081 : Forces 13 101 11 [1,3,0,8,9,0,7,6,0,5,10,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step72334 : Forces 13 101 10 [1,3,0,8,9,0,7,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step131077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131078⟩, True.intro⟩, True.intro⟩, step131079⟩, True.intro⟩, True.intro⟩, step131080⟩, True.intro⟩, step131081⟩, True.intro⟩
  decide +kernel

theorem step131082 : Forces 13 101 11 [1,3,0,8,0,9,7,6,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step131083 : Forces 13 101 11 [1,3,10,8,0,9,7,6,0,5,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step205903 : Forces 13 101 12 [1,3,0,8,10,9,7,6,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step205904 : Forces 13 101 12 [1,3,11,8,10,9,7,6,0,5,0,2] [] Required := by
  refine collision 1 4 5 8 22 ?_
  decide +kernel

theorem step205905 : Forces 13 101 12 [1,3,0,8,10,9,7,6,11,5,0,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step205906 : Forces 13 101 12 [1,3,0,8,10,9,7,6,0,5,11,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step131084 : Forces 13 101 11 [1,3,0,8,10,9,7,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step205903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205904⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205905⟩, True.intro⟩, step205906⟩, True.intro⟩
  decide +kernel

theorem step131085 : Forces 13 101 11 [1,3,0,8,0,9,7,6,10,5,0,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step205907 : Forces 13 101 12 [1,3,0,8,0,9,7,6,0,5,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step205908 : Forces 13 101 12 [1,3,11,8,0,9,7,6,0,5,10,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step416520 : Forces 13 101 15 [1,3,0,8,11,9,7,6,0,5,10,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step416521 : Forces 13 101 15 [1,3,14,8,11,9,7,6,0,5,10,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step416522 : Forces 13 101 15 [1,3,0,8,11,9,7,6,14,5,10,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step374015 : Forces 13 101 14 [1,3,0,8,11,9,7,6,0,5,10,2] [] Required := by
  refine splitGap ?_ step416520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416521⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416522⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296779 : Forces 13 101 13 [1,3,0,8,11,9,7,6,0,5,10,2] [] Required := by
  refine advance 6 8 ?_ step374015
  decide +kernel

theorem step205909 : Forces 13 101 12 [1,3,0,8,11,9,7,6,0,5,10,2] [] Required := by
  refine advance 10 12 ?_ step296779
  decide +kernel

theorem step205910 : Forces 13 101 12 [1,3,0,8,0,9,7,6,11,5,10,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step131086 : Forces 13 101 11 [1,3,0,8,0,9,7,6,0,5,10,2] [] Required := by
  refine splitGap ?_ step205907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205908⟩, True.intro⟩, step205909⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205910⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72335 : Forces 13 101 10 [1,3,0,8,0,9,7,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step131082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131083⟩, True.intro⟩, step131084⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131085⟩, True.intro⟩, step131086⟩, True.intro⟩
  decide +kernel

theorem step72336 : Forces 13 101 10 [1,3,0,8,0,0,7,6,9,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step131087 : Forces 13 101 11 [1,3,0,8,0,0,7,6,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step131088 : Forces 13 101 11 [1,3,10,8,0,0,7,6,0,5,9,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step296780 : Forces 13 101 13 [1,3,0,8,10,0,7,6,0,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step296781 : Forces 13 101 13 [1,3,12,8,10,0,7,6,0,5,9,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step437435 : Forces 13 101 16 [1,3,0,8,10,12,7,6,0,5,9,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step437436 : Forces 13 101 16 [1,3,15,8,10,12,7,6,0,5,9,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step437437 : Forces 13 101 16 [1,3,0,8,10,12,7,6,15,5,9,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step416523 : Forces 13 101 15 [1,3,0,8,10,12,7,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step437435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437436⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437437⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374016 : Forces 13 101 14 [1,3,0,8,10,12,7,6,0,5,9,2] [] Required := by
  refine advance 9 11 ?_ step416523
  decide +kernel

theorem step296782 : Forces 13 101 13 [1,3,0,8,10,12,7,6,0,5,9,2] [] Required := by
  refine advance 6 8 ?_ step374016
  decide +kernel

theorem step296783 : Forces 13 101 13 [1,3,0,8,10,0,7,6,12,5,9,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step205911 : Forces 13 101 12 [1,3,0,8,10,0,7,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step296780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296781⟩, True.intro⟩, True.intro⟩, step296782⟩, True.intro⟩, True.intro⟩, step296783⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131089 : Forces 13 101 11 [1,3,0,8,10,0,7,6,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step205911
  decide +kernel

theorem step296784 : Forces 13 101 13 [1,3,0,8,0,10,7,6,0,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step296785 : Forces 13 101 13 [1,3,12,8,0,10,7,6,0,5,9,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step437438 : Forces 13 101 16 [1,3,0,8,12,10,7,6,0,5,9,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step437439 : Forces 13 101 16 [1,3,15,8,12,10,7,6,0,5,9,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step437440 : Forces 13 101 16 [1,3,0,8,12,10,7,6,15,5,9,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step416524 : Forces 13 101 15 [1,3,0,8,12,10,7,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step437438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437439⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437440⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374017 : Forces 13 101 14 [1,3,0,8,12,10,7,6,0,5,9,2] [] Required := by
  refine advance 9 11 ?_ step416524
  decide +kernel

theorem step296786 : Forces 13 101 13 [1,3,0,8,12,10,7,6,0,5,9,2] [] Required := by
  refine advance 6 8 ?_ step374017
  decide +kernel

theorem step296787 : Forces 13 101 13 [1,3,0,8,0,10,7,6,12,5,9,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step205912 : Forces 13 101 12 [1,3,0,8,0,10,7,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step296784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296785⟩, True.intro⟩, step296786⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296787⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131090 : Forces 13 101 11 [1,3,0,8,0,10,7,6,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step205912
  decide +kernel

theorem step131091 : Forces 13 101 11 [1,3,0,8,0,0,7,6,10,5,9,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step72337 : Forces 13 101 10 [1,3,0,8,0,0,7,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step131087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131088⟩, True.intro⟩, step131089⟩, step131090⟩, True.intro⟩, True.intro⟩, step131091⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33587 : Forces 13 101 9 [1,3,0,8,0,0,7,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step72332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72333⟩, True.intro⟩, step72334⟩, step72335⟩, True.intro⟩, True.intro⟩, step72336⟩, True.intro⟩, step72337⟩, True.intro⟩
  decide +kernel

theorem step72338 : Forces 13 101 10 [1,3,0,0,8,0,7,6,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step72339 : Forces 13 101 10 [1,3,9,0,8,0,7,6,0,5,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step131092 : Forces 13 101 11 [1,3,0,9,8,0,7,6,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step131093 : Forces 13 101 11 [1,3,10,9,8,0,7,6,0,5,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step131094 : Forces 13 101 11 [1,3,0,9,8,10,7,6,0,5,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step131095 : Forces 13 101 11 [1,3,0,9,8,0,7,6,10,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step131096 : Forces 13 101 11 [1,3,0,9,8,0,7,6,0,5,10,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step72340 : Forces 13 101 10 [1,3,0,9,8,0,7,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step131092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131093⟩, True.intro⟩, True.intro⟩, step131094⟩, True.intro⟩, True.intro⟩, step131095⟩, True.intro⟩, step131096⟩, True.intro⟩
  decide +kernel

theorem step131097 : Forces 13 101 11 [1,3,0,0,8,9,7,6,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step131098 : Forces 13 101 11 [1,3,10,0,8,9,7,6,0,5,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step205913 : Forces 13 101 12 [1,3,0,10,8,9,7,6,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step205914 : Forces 13 101 12 [1,3,11,10,8,9,7,6,0,5,0,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step205915 : Forces 13 101 12 [1,3,0,10,8,9,7,6,11,5,0,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step205916 : Forces 13 101 12 [1,3,0,10,8,9,7,6,0,5,11,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step131099 : Forces 13 101 11 [1,3,0,10,8,9,7,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step205913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205914⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205915⟩, True.intro⟩, step205916⟩, True.intro⟩
  decide +kernel

theorem step131100 : Forces 13 101 11 [1,3,0,0,8,9,7,6,10,5,0,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step131101 : Forces 13 101 11 [1,3,0,0,8,9,7,6,0,5,10,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step72341 : Forces 13 101 10 [1,3,0,0,8,9,7,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step131097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131098⟩, step131099⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131100⟩, True.intro⟩, step131101⟩, True.intro⟩
  decide +kernel

theorem step72342 : Forces 13 101 10 [1,3,0,0,8,0,7,6,9,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step131102 : Forces 13 101 11 [1,3,0,0,8,0,7,6,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step131103 : Forces 13 101 11 [1,3,10,0,8,0,7,6,0,5,9,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step296788 : Forces 13 101 13 [1,3,0,10,8,0,7,6,0,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step296789 : Forces 13 101 13 [1,3,12,10,8,0,7,6,0,5,9,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step437441 : Forces 13 101 16 [1,3,0,10,8,12,7,6,0,5,9,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step437442 : Forces 13 101 16 [1,3,15,10,8,12,7,6,0,5,9,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step437443 : Forces 13 101 16 [1,3,0,10,8,12,7,6,15,5,9,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step416525 : Forces 13 101 15 [1,3,0,10,8,12,7,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step437441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437442⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437443⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374018 : Forces 13 101 14 [1,3,0,10,8,12,7,6,0,5,9,2] [] Required := by
  refine advance 9 11 ?_ step416525
  decide +kernel

theorem step296790 : Forces 13 101 13 [1,3,0,10,8,12,7,6,0,5,9,2] [] Required := by
  refine advance 6 8 ?_ step374018
  decide +kernel

theorem step296791 : Forces 13 101 13 [1,3,0,10,8,0,7,6,12,5,9,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step205917 : Forces 13 101 12 [1,3,0,10,8,0,7,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step296788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296789⟩, True.intro⟩, True.intro⟩, step296790⟩, True.intro⟩, True.intro⟩, step296791⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131104 : Forces 13 101 11 [1,3,0,10,8,0,7,6,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step205917
  decide +kernel

theorem step296792 : Forces 13 101 13 [1,3,0,0,8,10,7,6,0,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step296793 : Forces 13 101 13 [1,3,12,0,8,10,7,6,0,5,9,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step437444 : Forces 13 101 16 [1,3,0,12,8,10,7,6,0,5,9,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step437445 : Forces 13 101 16 [1,3,15,12,8,10,7,6,0,5,9,2] [] Required := by
  refine collision 0 4 4 8 31 ?_
  decide +kernel

theorem step437446 : Forces 13 101 16 [1,3,0,12,8,10,7,6,15,5,9,2] [] Required := by
  refine collision 4 8 8 12 31 ?_
  decide +kernel

theorem step416526 : Forces 13 101 15 [1,3,0,12,8,10,7,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step437444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437445⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437446⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374019 : Forces 13 101 14 [1,3,0,12,8,10,7,6,0,5,9,2] [] Required := by
  refine advance 9 11 ?_ step416526
  decide +kernel

theorem step296794 : Forces 13 101 13 [1,3,0,12,8,10,7,6,0,5,9,2] [] Required := by
  refine advance 6 8 ?_ step374019
  decide +kernel

theorem step296795 : Forces 13 101 13 [1,3,0,0,8,10,7,6,12,5,9,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step205918 : Forces 13 101 12 [1,3,0,0,8,10,7,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step296792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296793⟩, step296794⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296795⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131105 : Forces 13 101 11 [1,3,0,0,8,10,7,6,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step205918
  decide +kernel

theorem step131106 : Forces 13 101 11 [1,3,0,0,8,0,7,6,10,5,9,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step72343 : Forces 13 101 10 [1,3,0,0,8,0,7,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step131102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131103⟩, step131104⟩, True.intro⟩, step131105⟩, True.intro⟩, True.intro⟩, step131106⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33588 : Forces 13 101 9 [1,3,0,0,8,0,7,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step72338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72339⟩, step72340⟩, True.intro⟩, step72341⟩, True.intro⟩, True.intro⟩, step72342⟩, True.intro⟩, step72343⟩, True.intro⟩
  decide +kernel

theorem step72344 : Forces 13 101 10 [1,3,0,0,0,8,7,6,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step72345 : Forces 13 101 10 [1,3,9,0,0,8,7,6,0,5,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step131107 : Forces 13 101 11 [1,3,0,9,0,8,7,6,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step131108 : Forces 13 101 11 [1,3,10,9,0,8,7,6,0,5,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step205919 : Forces 13 101 12 [1,3,0,9,10,8,7,6,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step205920 : Forces 13 101 12 [1,3,11,9,10,8,7,6,0,5,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step205921 : Forces 13 101 12 [1,3,0,9,10,8,7,6,11,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d02c518828c2),(1,p 0x64c5a862d224418820c2),(1,p 0x3262d41c318818c2)] ?_
  decide +kernel

theorem step205922 : Forces 13 101 12 [1,3,0,9,10,8,7,6,0,5,11,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step131109 : Forces 13 101 11 [1,3,0,9,10,8,7,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step205919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205920⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205921⟩, True.intro⟩, step205922⟩, True.intro⟩
  decide +kernel

theorem step131110 : Forces 13 101 11 [1,3,0,9,0,8,7,6,10,5,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step131111 : Forces 13 101 11 [1,3,0,9,0,8,7,6,0,5,10,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step72346 : Forces 13 101 10 [1,3,0,9,0,8,7,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step131107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131108⟩, True.intro⟩, step131109⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131110⟩, True.intro⟩, step131111⟩, True.intro⟩
  decide +kernel

theorem step131112 : Forces 13 101 11 [1,3,0,0,9,8,7,6,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step131113 : Forces 13 101 11 [1,3,10,0,9,8,7,6,0,5,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step205923 : Forces 13 101 12 [1,3,0,10,9,8,7,6,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step205924 : Forces 13 101 12 [1,3,11,10,9,8,7,6,0,5,0,2] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step205925 : Forces 13 101 12 [1,3,0,10,9,8,7,6,11,5,0,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step205926 : Forces 13 101 12 [1,3,0,10,9,8,7,6,0,5,11,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step131114 : Forces 13 101 11 [1,3,0,10,9,8,7,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step205923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205924⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205925⟩, True.intro⟩, step205926⟩, True.intro⟩
  decide +kernel

theorem step131115 : Forces 13 101 11 [1,3,0,0,9,8,7,6,10,5,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step131116 : Forces 13 101 11 [1,3,0,0,9,8,7,6,0,5,10,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step72347 : Forces 13 101 10 [1,3,0,0,9,8,7,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step131112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131113⟩, step131114⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131115⟩, True.intro⟩, step131116⟩, True.intro⟩
  decide +kernel

theorem step72348 : Forces 13 101 10 [1,3,0,0,0,8,7,6,9,5,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step131117 : Forces 13 101 11 [1,3,0,0,0,8,7,6,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step131118 : Forces 13 101 11 [1,3,10,0,0,8,7,6,0,5,9,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step296796 : Forces 13 101 13 [1,3,0,10,0,8,7,6,0,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step296797 : Forces 13 101 13 [1,3,12,10,0,8,7,6,0,5,9,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step449737 : Forces 13 101 18 [1,3,0,10,12,8,7,6,0,5,9,2] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449738 : Forces 13 101 18 [1,3,17,10,12,8,7,6,0,5,9,2] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step449739 : Forces 13 101 18 [1,3,0,10,12,8,7,6,17,5,9,2] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step446194 : Forces 13 101 17 [1,3,0,10,12,8,7,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step449737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449738⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449739⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437447 : Forces 13 101 16 [1,3,0,10,12,8,7,6,0,5,9,2] [] Required := by
  refine advance 9 12 ?_ step446194
  decide +kernel

theorem step416527 : Forces 13 101 15 [1,3,0,10,12,8,7,6,0,5,9,2] [] Required := by
  refine advance 5 7 ?_ step437447
  decide +kernel

theorem step374020 : Forces 13 101 14 [1,3,0,10,12,8,7,6,0,5,9,2] [] Required := by
  refine advance 9 11 ?_ step416527
  decide +kernel

theorem step296798 : Forces 13 101 13 [1,3,0,10,12,8,7,6,0,5,9,2] [] Required := by
  refine advance 6 8 ?_ step374020
  decide +kernel

theorem step296799 : Forces 13 101 13 [1,3,0,10,0,8,7,6,12,5,9,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step205927 : Forces 13 101 12 [1,3,0,10,0,8,7,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step296796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296797⟩, True.intro⟩, step296798⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296799⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131119 : Forces 13 101 11 [1,3,0,10,0,8,7,6,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step205927
  decide +kernel

theorem step296800 : Forces 13 101 13 [1,3,0,0,10,8,7,6,0,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step296801 : Forces 13 101 13 [1,3,12,0,10,8,7,6,0,5,9,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step449740 : Forces 13 101 18 [1,3,0,12,10,8,7,6,0,5,9,2] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449741 : Forces 13 101 18 [1,3,17,12,10,8,7,6,0,5,9,2] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step449742 : Forces 13 101 18 [1,3,0,12,10,8,7,6,17,5,9,2] [] Required := by
  refine collision 4 8 8 11 31 ?_
  decide +kernel

theorem step446195 : Forces 13 101 17 [1,3,0,12,10,8,7,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step449740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449741⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449742⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437448 : Forces 13 101 16 [1,3,0,12,10,8,7,6,0,5,9,2] [] Required := by
  refine advance 9 12 ?_ step446195
  decide +kernel

theorem step416528 : Forces 13 101 15 [1,3,0,12,10,8,7,6,0,5,9,2] [] Required := by
  refine advance 5 7 ?_ step437448
  decide +kernel

theorem step374021 : Forces 13 101 14 [1,3,0,12,10,8,7,6,0,5,9,2] [] Required := by
  refine advance 9 11 ?_ step416528
  decide +kernel

theorem step296802 : Forces 13 101 13 [1,3,0,12,10,8,7,6,0,5,9,2] [] Required := by
  refine advance 6 8 ?_ step374021
  decide +kernel

theorem step296803 : Forces 13 101 13 [1,3,0,0,10,8,7,6,12,5,9,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step205928 : Forces 13 101 12 [1,3,0,0,10,8,7,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step296800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296801⟩, step296802⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296803⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131120 : Forces 13 101 11 [1,3,0,0,10,8,7,6,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step205928
  decide +kernel

theorem step131121 : Forces 13 101 11 [1,3,0,0,0,8,7,6,10,5,9,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step72349 : Forces 13 101 10 [1,3,0,0,0,8,7,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step131117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131118⟩, step131119⟩, step131120⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131121⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33589 : Forces 13 101 9 [1,3,0,0,0,8,7,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step72344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72345⟩, step72346⟩, step72347⟩, True.intro⟩, True.intro⟩, True.intro⟩, step72348⟩, True.intro⟩, step72349⟩, True.intro⟩
  decide +kernel

theorem step33590 : Forces 13 101 9 [1,3,0,0,0,0,7,6,8,5,0,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step33591 : Forces 13 101 9 [1,3,0,0,0,0,7,6,0,5,8,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step14744 : Forces 13 101 8 [1,3,0,0,0,0,7,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step33585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33586⟩, step33587⟩, step33588⟩, step33589⟩, True.intro⟩, True.intro⟩, step33590⟩, True.intro⟩, step33591⟩, True.intro⟩
  decide +kernel

theorem step14745 : Forces 13 101 8 [1,3,0,0,0,0,0,6,7,5,0,2] [] Required := by
  refine priced 40 [(3,p 0xc98b50c5a462d055344d34518828c2),(1,p 0xc98b50c5a462d05533cd24418820c2),(1,p 0xc98b50c5a462d04d134d24318818c2)] ?_
  decide +kernel

end Pure13L101
