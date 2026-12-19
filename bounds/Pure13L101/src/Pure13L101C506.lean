import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step29162 : Forces 13 101 9 [1,4,0,0,0,7,0,6,0,2,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step62039 : Forces 13 101 10 [1,4,8,0,0,7,0,6,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step62040 : Forces 13 101 10 [1,4,8,9,0,7,0,6,0,2,0,3] [] Required := by
  refine priced 4 [(1,p 0x64c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step114809 : Forces 13 101 11 [1,4,8,0,9,7,0,6,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step114810 : Forces 13 101 11 [1,4,8,10,9,7,0,6,0,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step114811 : Forces 13 101 11 [1,4,8,0,9,7,10,6,0,2,0,3] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step114812 : Forces 13 101 11 [1,4,8,0,9,7,0,6,10,2,0,3] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step114813 : Forces 13 101 11 [1,4,8,0,9,7,0,6,0,2,10,3] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step62041 : Forces 13 101 10 [1,4,8,0,9,7,0,6,0,2,0,3] [] Required := by
  refine splitGap ?_ step114809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114810⟩, True.intro⟩, True.intro⟩, step114811⟩, True.intro⟩, step114812⟩, True.intro⟩, step114813⟩, True.intro⟩
  decide +kernel

theorem step62042 : Forces 13 101 10 [1,4,8,0,0,7,9,6,0,2,0,3] [] Required := by
  refine priced 10001 [(1667,p 0xc98b51529281e58841842082102),(833,p 0x3262d454a4a07922106)] ?_
  decide +kernel

theorem step62043 : Forces 13 101 10 [1,4,8,0,0,7,0,6,9,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62278a41852082902),(1,p 0x19316a18b49320e61e68841842082102),(1,p 0xc98b5111ce61a2908)] ?_
  decide +kernel

theorem step62044 : Forces 13 101 10 [1,4,8,0,0,7,0,6,0,2,9,3] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step29163 : Forces 13 101 9 [1,4,8,0,0,7,0,6,0,2,0,3] [] Required := by
  refine splitGap ?_ step62039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step62040⟩, step62041⟩, True.intro⟩, step62042⟩, True.intro⟩, step62043⟩, True.intro⟩, step62044⟩, True.intro⟩
  decide +kernel

theorem step62045 : Forces 13 101 10 [1,4,0,8,0,7,0,6,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step62046 : Forces 13 101 10 [1,4,9,8,0,7,0,6,0,2,0,3] [] Required := by
  refine priced 4 [(1,p 0x64c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step114814 : Forces 13 101 11 [1,4,0,8,9,7,0,6,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step114815 : Forces 13 101 11 [1,4,10,8,9,7,0,6,0,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step114816 : Forces 13 101 11 [1,4,0,8,9,7,10,6,0,2,0,3] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step114817 : Forces 13 101 11 [1,4,0,8,9,7,0,6,10,2,0,3] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step182803 : Forces 13 101 12 [1,4,0,8,9,7,0,6,0,2,10,3] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step182804 : Forces 13 101 12 [1,4,11,8,9,7,0,6,0,2,10,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step182805 : Forces 13 101 12 [1,4,0,8,9,7,11,6,0,2,10,3] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step182806 : Forces 13 101 12 [1,4,0,8,9,7,0,6,11,2,10,3] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step114818 : Forces 13 101 11 [1,4,0,8,9,7,0,6,0,2,10,3] [] Required := by
  refine splitGap ?_ step182803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182804⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182805⟩, True.intro⟩, step182806⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62047 : Forces 13 101 10 [1,4,0,8,9,7,0,6,0,2,0,3] [] Required := by
  refine splitGap ?_ step114814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114815⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114816⟩, True.intro⟩, step114817⟩, True.intro⟩, step114818⟩, True.intro⟩
  decide +kernel

theorem step114819 : Forces 13 101 11 [1,4,0,8,0,7,9,6,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step114820 : Forces 13 101 11 [1,4,10,8,0,7,9,6,0,2,0,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step114821 : Forces 13 101 11 [1,4,0,8,10,7,9,6,0,2,0,3] [] Required := by
  refine priced 12 [(1,p 0x64c5a8c98940a49c524c34618830c2)] ?_
  decide +kernel

theorem step114822 : Forces 13 101 11 [1,4,0,8,0,7,9,6,10,2,0,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step114823 : Forces 13 101 11 [1,4,0,8,0,7,9,6,0,2,10,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step62048 : Forces 13 101 10 [1,4,0,8,0,7,9,6,0,2,0,3] [] Required := by
  refine splitGap ?_ step114819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114820⟩, True.intro⟩, step114821⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114822⟩, True.intro⟩, step114823⟩, True.intro⟩
  decide +kernel

theorem step62049 : Forces 13 101 10 [1,4,0,8,0,7,0,6,9,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62239482c518828c2),(1,p 0x19316a18b49320e61e314824418820c2),(1,p 0xc98b5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step114824 : Forces 13 101 11 [1,4,0,8,0,7,0,6,0,2,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step114825 : Forces 13 101 11 [1,4,10,8,0,7,0,6,0,2,9,3] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step359089 : Forces 13 101 14 [1,4,0,8,10,7,0,6,0,2,9,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step359090 : Forces 13 101 14 [1,4,13,8,10,7,0,6,0,2,9,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step434330 : Forces 13 101 16 [1,4,0,8,10,7,13,6,0,2,9,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434331 : Forces 13 101 16 [1,4,15,8,10,7,13,6,0,2,9,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step434332 : Forces 13 101 16 [1,4,0,8,10,7,13,6,15,2,9,3] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step409120 : Forces 13 101 15 [1,4,0,8,10,7,13,6,0,2,9,3] [] Required := by
  refine splitGap ?_ step434330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434331⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434332⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359091 : Forces 13 101 14 [1,4,0,8,10,7,13,6,0,2,9,3] [] Required := by
  refine advance 9 12 ?_ step409120
  decide +kernel

theorem step359092 : Forces 13 101 14 [1,4,0,8,10,7,0,6,13,2,9,3] [] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step270555 : Forces 13 101 13 [1,4,0,8,10,7,0,6,0,2,9,3] [] Required := by
  refine splitGap ?_ step359089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359090⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359091⟩, True.intro⟩, step359092⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182807 : Forces 13 101 12 [1,4,0,8,10,7,0,6,0,2,9,3] [] Required := by
  refine advance 10 12 ?_ step270555
  decide +kernel

theorem step114826 : Forces 13 101 11 [1,4,0,8,10,7,0,6,0,2,9,3] [] Required := by
  refine advance 9 11 ?_ step182807
  decide +kernel

theorem step359093 : Forces 13 101 14 [1,4,0,8,0,7,10,6,0,2,9,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step359094 : Forces 13 101 14 [1,4,13,8,0,7,10,6,0,2,9,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step434333 : Forces 13 101 16 [1,4,0,8,13,7,10,6,0,2,9,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434334 : Forces 13 101 16 [1,4,15,8,13,7,10,6,0,2,9,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step434335 : Forces 13 101 16 [1,4,0,8,13,7,10,6,15,2,9,3] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step409121 : Forces 13 101 15 [1,4,0,8,13,7,10,6,0,2,9,3] [] Required := by
  refine splitGap ?_ step434333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434334⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434335⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359095 : Forces 13 101 14 [1,4,0,8,13,7,10,6,0,2,9,3] [] Required := by
  refine advance 9 12 ?_ step409121
  decide +kernel

theorem step359096 : Forces 13 101 14 [1,4,0,8,0,7,10,6,13,2,9,3] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step270556 : Forces 13 101 13 [1,4,0,8,0,7,10,6,0,2,9,3] [] Required := by
  refine splitGap ?_ step359093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359094⟩, True.intro⟩, step359095⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359096⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182808 : Forces 13 101 12 [1,4,0,8,0,7,10,6,0,2,9,3] [] Required := by
  refine advance 10 12 ?_ step270556
  decide +kernel

theorem step114827 : Forces 13 101 11 [1,4,0,8,0,7,10,6,0,2,9,3] [] Required := by
  refine advance 9 11 ?_ step182808
  decide +kernel

theorem step114828 : Forces 13 101 11 [1,4,0,8,0,7,0,6,10,2,9,3] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step62050 : Forces 13 101 10 [1,4,0,8,0,7,0,6,0,2,9,3] [] Required := by
  refine splitGap ?_ step114824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114825⟩, True.intro⟩, step114826⟩, True.intro⟩, step114827⟩, True.intro⟩, step114828⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29164 : Forces 13 101 9 [1,4,0,8,0,7,0,6,0,2,0,3] [] Required := by
  refine splitGap ?_ step62045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62046⟩, True.intro⟩, step62047⟩, True.intro⟩, step62048⟩, True.intro⟩, step62049⟩, True.intro⟩, step62050⟩, True.intro⟩
  decide +kernel

theorem step62051 : Forces 13 101 10 [1,4,0,0,8,7,0,6,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step114829 : Forces 13 101 11 [1,4,9,0,8,7,0,6,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step114830 : Forces 13 101 11 [1,4,9,10,8,7,0,6,0,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step114831 : Forces 13 101 11 [1,4,9,0,8,7,10,6,0,2,0,3] [] Required := by
  refine priced 16 [(1,p 0x3262d454a4a068a41842082102),(3,p 0xc98b5152928162106)] ?_
  decide +kernel

theorem step114832 : Forces 13 101 11 [1,4,9,0,8,7,0,6,10,2,0,3] [] Required := by
  refine priced 10000 [(48,p 0x19316a18b48c5a0b94730939489041862083102),(104,p 0x19316a18b48c5a0b94730939478e41862083102),(48,p 0x19316a18b48c5a0b94730839478e41862083102),(19,p 0x19316a18b48c5a0b90730839478e41852082902),(200,p 0x19316a18b48c5a0b90730839468c41852082902),(200,p 0x19316a18b48c5a0a90730839468c41852082902),(19,p 0x19316a18b48b5a0a90730839468c41852082902),(19,p 0x19316a18b48b5a0890730739468a41852082902),(57,p 0x19316a18b48b5a0890730739458a41842082102),(38,p 0xc98b50c5a4890730739458a41842082102),(19,p 0x3262d444839858a41842082102),(915,p 0xc98b5111ce6122106)] ?_
  decide +kernel

theorem step114833 : Forces 13 101 11 [1,4,9,0,8,7,0,6,0,2,10,3] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step62052 : Forces 13 101 10 [1,4,9,0,8,7,0,6,0,2,0,3] [] Required := by
  refine splitGap ?_ step114829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114830⟩, True.intro⟩, True.intro⟩, step114831⟩, True.intro⟩, step114832⟩, True.intro⟩, step114833⟩, True.intro⟩
  decide +kernel

theorem step114834 : Forces 13 101 11 [1,4,0,9,8,7,0,6,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step114835 : Forces 13 101 11 [1,4,10,9,8,7,0,6,0,2,0,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step114836 : Forces 13 101 11 [1,4,0,9,8,7,10,6,0,2,0,3] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step114837 : Forces 13 101 11 [1,4,0,9,8,7,0,6,10,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0992730839439c82c518828c2),(1,p 0x64c5a862d24c839839ca24418820c2),(1,p 0x19316a2239cc1c318818c2)] ?_
  decide +kernel

theorem step114838 : Forces 13 101 11 [1,4,0,9,8,7,0,6,0,2,10,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step62053 : Forces 13 101 10 [1,4,0,9,8,7,0,6,0,2,0,3] [] Required := by
  refine splitGap ?_ step114834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114835⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114836⟩, True.intro⟩, step114837⟩, True.intro⟩, step114838⟩, True.intro⟩
  decide +kernel

theorem step62054 : Forces 13 101 10 [1,4,0,0,8,7,9,6,0,2,0,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step62055 : Forces 13 101 10 [1,4,0,0,8,7,0,6,9,2,0,3] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step114839 : Forces 13 101 11 [1,4,0,0,8,7,0,6,0,2,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step114840 : Forces 13 101 11 [1,4,10,0,8,7,0,6,0,2,9,3] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step359097 : Forces 13 101 14 [1,4,0,10,8,7,0,6,0,2,9,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step359098 : Forces 13 101 14 [1,4,13,10,8,7,0,6,0,2,9,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step445283 : Forces 13 101 17 [1,4,0,10,8,7,13,6,0,2,9,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445284 : Forces 13 101 17 [1,4,16,10,8,7,13,6,0,2,9,3] [] Required := by
  refine collision 2 4 5 8 26 ?_
  decide +kernel

theorem step445285 : Forces 13 101 17 [1,4,0,10,8,7,13,6,16,2,9,3] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step434336 : Forces 13 101 16 [1,4,0,10,8,7,13,6,0,2,9,3] [] Required := by
  refine splitGap ?_ step445283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445284⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445285⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409122 : Forces 13 101 15 [1,4,0,10,8,7,13,6,0,2,9,3] [] Required := by
  refine advance 4 6 ?_ step434336
  decide +kernel

theorem step359099 : Forces 13 101 14 [1,4,0,10,8,7,13,6,0,2,9,3] [] Required := by
  refine advance 9 12 ?_ step409122
  decide +kernel

theorem step359100 : Forces 13 101 14 [1,4,0,10,8,7,0,6,13,2,9,3] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step270557 : Forces 13 101 13 [1,4,0,10,8,7,0,6,0,2,9,3] [] Required := by
  refine splitGap ?_ step359097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359098⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359099⟩, True.intro⟩, step359100⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182809 : Forces 13 101 12 [1,4,0,10,8,7,0,6,0,2,9,3] [] Required := by
  refine advance 10 12 ?_ step270557
  decide +kernel

theorem step114841 : Forces 13 101 11 [1,4,0,10,8,7,0,6,0,2,9,3] [] Required := by
  refine advance 9 11 ?_ step182809
  decide +kernel

theorem step114842 : Forces 13 101 11 [1,4,0,0,8,7,10,6,0,2,9,3] [] Required := by
  refine priced 4 [(1,p 0xa94940d1c318818c2),(1,p 0x1218c6)] ?_
  decide +kernel

theorem step114843 : Forces 13 101 11 [1,4,0,0,8,7,0,6,10,2,9,3] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step62056 : Forces 13 101 10 [1,4,0,0,8,7,0,6,0,2,9,3] [] Required := by
  refine splitGap ?_ step114839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114840⟩, step114841⟩, True.intro⟩, True.intro⟩, step114842⟩, True.intro⟩, step114843⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29165 : Forces 13 101 9 [1,4,0,0,8,7,0,6,0,2,0,3] [] Required := by
  refine splitGap ?_ step62051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62052⟩, step62053⟩, True.intro⟩, True.intro⟩, step62054⟩, True.intro⟩, step62055⟩, True.intro⟩, step62056⟩, True.intro⟩
  decide +kernel

theorem step62057 : Forces 13 101 10 [1,4,0,0,0,7,8,6,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step62058 : Forces 13 101 10 [1,4,9,0,0,7,8,6,0,2,0,3] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step114844 : Forces 13 101 11 [1,4,0,9,0,7,8,6,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step114845 : Forces 13 101 11 [1,4,10,9,0,7,8,6,0,2,0,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step182810 : Forces 13 101 12 [1,4,0,9,10,7,8,6,0,2,0,3] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step182811 : Forces 13 101 12 [1,4,11,9,10,7,8,6,0,2,0,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step182812 : Forces 13 101 12 [1,4,0,9,10,7,8,6,11,2,0,3] [] Required := by
  refine collision 3 5 7 10 19 ?_
  decide +kernel

theorem step182813 : Forces 13 101 12 [1,4,0,9,10,7,8,6,0,2,11,3] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step114846 : Forces 13 101 11 [1,4,0,9,10,7,8,6,0,2,0,3] [] Required := by
  refine splitGap ?_ step182810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182811⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182812⟩, True.intro⟩, step182813⟩, True.intro⟩
  decide +kernel

theorem step114847 : Forces 13 101 11 [1,4,0,9,0,7,8,6,10,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step114848 : Forces 13 101 11 [1,4,0,9,0,7,8,6,0,2,10,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step62059 : Forces 13 101 10 [1,4,0,9,0,7,8,6,0,2,0,3] [] Required := by
  refine splitGap ?_ step114844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114845⟩, True.intro⟩, step114846⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114847⟩, True.intro⟩, step114848⟩, True.intro⟩
  decide +kernel

theorem step62060 : Forces 13 101 10 [1,4,0,0,9,7,8,6,0,2,0,3] [] Required := by
  refine priced 16 [(1,p 0x19316a326250292714931134518828c2),(2,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step62061 : Forces 13 101 10 [1,4,0,0,0,7,8,6,9,2,0,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step62062 : Forces 13 101 10 [1,4,0,0,0,7,8,6,0,2,9,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step29166 : Forces 13 101 9 [1,4,0,0,0,7,8,6,0,2,0,3] [] Required := by
  refine splitGap ?_ step62057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62058⟩, step62059⟩, step62060⟩, True.intro⟩, True.intro⟩, True.intro⟩, step62061⟩, True.intro⟩, step62062⟩, True.intro⟩
  decide +kernel

theorem step29167 : Forces 13 101 9 [1,4,0,0,0,7,0,6,8,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc44f2c518828c2),(1,p 0x3262d431692641cc3cd24418820c2),(1,p 0x19316a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step62063 : Forces 13 101 10 [1,4,0,0,0,7,0,6,0,2,8,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step62064 : Forces 13 101 10 [1,4,9,0,0,7,0,6,0,2,8,3] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step270558 : Forces 13 101 13 [1,4,0,9,0,7,0,6,0,2,8,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step270559 : Forces 13 101 13 [1,4,12,9,0,7,0,6,0,2,8,3] [] Required := by
  refine priced 4 [(1,p 0xa94941120e61a2948),(1,p 0x294a)] ?_
  decide +kernel

theorem step409123 : Forces 13 101 15 [1,4,0,9,12,7,0,6,0,2,8,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step409124 : Forces 13 101 15 [1,4,14,9,12,7,0,6,0,2,8,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step409125 : Forces 13 101 15 [1,4,0,9,12,7,14,6,0,2,8,3] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step409126 : Forces 13 101 15 [1,4,0,9,12,7,0,6,14,2,8,3] [] Required := by
  refine priced 9996 [(45,p 0xb96730939441c83c618830c2),(128,p 0xb96730839441c834618830c2),(45,p 0xa94730839439c834618830c2),(21,p 0x890730839439c834418820c2),(12,p 0x44839841ca24418820c2),(907,p 0x44839839ca24418820c2),(21,p 0x44839839ca24318818c2),(317,p 0x44839839ca1c318818c2),(66,p 0x2241cc1c318818c2),(140,p 0x1e39cc1c318818c2)] ?_
  decide +kernel

theorem step359101 : Forces 13 101 14 [1,4,0,9,12,7,0,6,0,2,8,3] [] Required := by
  refine splitGap ?_ step409123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409124⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409125⟩, True.intro⟩, step409126⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270560 : Forces 13 101 13 [1,4,0,9,12,7,0,6,0,2,8,3] [] Required := by
  refine advance 9 12 ?_ step359101
  decide +kernel

theorem step409127 : Forces 13 101 15 [1,4,0,9,0,7,12,6,0,2,8,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step409128 : Forces 13 101 15 [1,4,14,9,0,7,12,6,0,2,8,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step434337 : Forces 13 101 16 [1,4,0,9,14,7,12,6,0,2,8,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434338 : Forces 13 101 16 [1,4,15,9,14,7,12,6,0,2,8,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step434339 : Forces 13 101 16 [1,4,0,9,14,7,12,6,15,2,8,3] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step409129 : Forces 13 101 15 [1,4,0,9,14,7,12,6,0,2,8,3] [] Required := by
  refine splitGap ?_ step434337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434338⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434339⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409130 : Forces 13 101 15 [1,4,0,9,0,7,12,6,14,2,8,3] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step359102 : Forces 13 101 14 [1,4,0,9,0,7,12,6,0,2,8,3] [] Required := by
  refine splitGap ?_ step409127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409128⟩, True.intro⟩, step409129⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409130⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270561 : Forces 13 101 13 [1,4,0,9,0,7,12,6,0,2,8,3] [] Required := by
  refine advance 9 12 ?_ step359102
  decide +kernel

theorem step270562 : Forces 13 101 13 [1,4,0,9,0,7,0,6,12,2,8,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step182814 : Forces 13 101 12 [1,4,0,9,0,7,0,6,0,2,8,3] [] Required := by
  refine splitGap ?_ step270558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270559⟩, True.intro⟩, step270560⟩, True.intro⟩, step270561⟩, True.intro⟩, step270562⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114849 : Forces 13 101 11 [1,4,0,9,0,7,0,6,0,2,8,3] [] Required := by
  refine advance 10 12 ?_ step182814
  decide +kernel

theorem step62065 : Forces 13 101 10 [1,4,0,9,0,7,0,6,0,2,8,3] [] Required := by
  refine advance 9 11 ?_ step114849
  decide +kernel

theorem step270563 : Forces 13 101 13 [1,4,0,0,9,7,0,6,0,2,8,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step270564 : Forces 13 101 13 [1,4,12,0,9,7,0,6,0,2,8,3] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step409131 : Forces 13 101 15 [1,4,0,12,9,7,0,6,0,2,8,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step434340 : Forces 13 101 16 [1,4,14,12,9,7,0,6,0,2,8,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step434341 : Forces 13 101 16 [1,4,14,12,9,7,15,6,0,2,8,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step434342 : Forces 13 101 16 [1,4,14,12,9,7,0,6,15,2,8,3] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step409132 : Forces 13 101 15 [1,4,14,12,9,7,0,6,0,2,8,3] [] Required := by
  refine splitGap ?_ step434340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434341⟩, True.intro⟩, step434342⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409133 : Forces 13 101 15 [1,4,0,12,9,7,14,6,0,2,8,3] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step409134 : Forces 13 101 15 [1,4,0,12,9,7,0,6,14,2,8,3] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step359103 : Forces 13 101 14 [1,4,0,12,9,7,0,6,0,2,8,3] [] Required := by
  refine splitGap ?_ step409131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409132⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409133⟩, True.intro⟩, step409134⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270565 : Forces 13 101 13 [1,4,0,12,9,7,0,6,0,2,8,3] [] Required := by
  refine advance 9 12 ?_ step359103
  decide +kernel

theorem step409135 : Forces 13 101 15 [1,4,0,0,9,7,12,6,0,2,8,3] [14] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step409136 : Forces 13 101 15 [1,4,14,0,9,7,12,6,0,2,8,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step434343 : Forces 13 101 16 [1,4,0,14,9,7,12,6,0,2,8,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434344 : Forces 13 101 16 [1,4,15,14,9,7,12,6,0,2,8,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step434345 : Forces 13 101 16 [1,4,0,14,9,7,12,6,15,2,8,3] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step409137 : Forces 13 101 15 [1,4,0,14,9,7,12,6,0,2,8,3] [] Required := by
  refine splitGap ?_ step434343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434344⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434345⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409138 : Forces 13 101 15 [1,4,0,0,9,7,12,6,14,2,8,3] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step359104 : Forces 13 101 14 [1,4,0,0,9,7,12,6,0,2,8,3] [] Required := by
  refine splitGap ?_ step409135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409136⟩, step409137⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409138⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270566 : Forces 13 101 13 [1,4,0,0,9,7,12,6,0,2,8,3] [] Required := by
  refine advance 9 12 ?_ step359104
  decide +kernel

theorem step270567 : Forces 13 101 13 [1,4,0,0,9,7,0,6,12,2,8,3] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step182815 : Forces 13 101 12 [1,4,0,0,9,7,0,6,0,2,8,3] [] Required := by
  refine splitGap ?_ step270563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270564⟩, step270565⟩, True.intro⟩, True.intro⟩, step270566⟩, True.intro⟩, step270567⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114850 : Forces 13 101 11 [1,4,0,0,9,7,0,6,0,2,8,3] [] Required := by
  refine advance 10 12 ?_ step182815
  decide +kernel

theorem step62066 : Forces 13 101 10 [1,4,0,0,9,7,0,6,0,2,8,3] [] Required := by
  refine advance 9 11 ?_ step114850
  decide +kernel

theorem step62067 : Forces 13 101 10 [1,4,0,0,0,7,9,6,0,2,8,3] [] Required := by
  refine priced 1 [(1,p 0x94a459218c6)] ?_
  decide +kernel

theorem step62068 : Forces 13 101 10 [1,4,0,0,0,7,0,6,9,2,8,3] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step29168 : Forces 13 101 9 [1,4,0,0,0,7,0,6,0,2,8,3] [] Required := by
  refine splitGap ?_ step62063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62064⟩, step62065⟩, step62066⟩, True.intro⟩, step62067⟩, True.intro⟩, step62068⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13373 : Forces 13 101 8 [1,4,0,0,0,7,0,6,0,2,0,3] [] Required := by
  refine splitGap ?_ step29162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29163⟩, step29164⟩, step29165⟩, True.intro⟩, step29166⟩, True.intro⟩, step29167⟩, True.intro⟩, step29168⟩, True.intro⟩
  decide +kernel

theorem step29169 : Forces 13 101 9 [1,4,0,0,0,0,7,6,0,2,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f2c518828c2),(1,p 0xc98b51925281293913cd24418820c2),(1,p 0x64c5a8992940f34b1c318818c2)] ?_
  decide +kernel

theorem step29170 : Forces 13 101 9 [1,4,8,0,0,0,7,6,0,2,0,3] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step62069 : Forces 13 101 10 [1,4,0,8,0,0,7,6,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step62070 : Forces 13 101 10 [1,4,9,8,0,0,7,6,0,2,0,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step114851 : Forces 13 101 11 [1,4,0,8,9,0,7,6,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step114852 : Forces 13 101 11 [1,4,10,8,9,0,7,6,0,2,0,3] [] Required := by
  refine priced 10000 [(48,p 0x19316a3262502d272a498a20c41061863083182),(104,p 0x19316a3262502d272a498a1cc40e61863083182),(48,p 0x19316a3262502d272a418a1cc40e61863083182),(19,p 0x64c5a8c98940b49c89062873103986),(200,p 0x64c5a8c98940b49c89062863103186),(200,p 0x64c5a8c98940a49c89062863103186),(19,p 0x64c5a8c96940a49c89062863103186),(19,p 0x19316a325a504473143188),(57,p 0xc98b5192d2822398a),(38,p 0xc98b519292822398a),(19,p 0xc98b515292822318a),(915,p 0x3262d429291e318a)] ?_
  decide +kernel

theorem step114853 : Forces 13 101 11 [1,4,0,8,9,10,7,6,0,2,0,3] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step114854 : Forces 13 101 11 [1,4,0,8,9,0,7,6,10,2,0,3] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step114855 : Forces 13 101 11 [1,4,0,8,9,0,7,6,0,2,10,3] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step62071 : Forces 13 101 10 [1,4,0,8,9,0,7,6,0,2,0,3] [] Required := by
  refine splitGap ?_ step114851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114852⟩, True.intro⟩, True.intro⟩, step114853⟩, True.intro⟩, True.intro⟩, step114854⟩, True.intro⟩, step114855⟩, True.intro⟩
  decide +kernel

theorem step114856 : Forces 13 101 11 [1,4,0,8,0,9,7,6,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step114857 : Forces 13 101 11 [1,4,10,8,0,9,7,6,0,2,0,3] [] Required := by
  refine collision 1 4 5 8 22 ?_
  decide +kernel

theorem step182816 : Forces 13 101 12 [1,4,0,8,10,9,7,6,0,2,0,3] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step182817 : Forces 13 101 12 [1,4,11,8,10,9,7,6,0,2,0,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step182818 : Forces 13 101 12 [1,4,0,8,10,9,7,6,11,2,0,3] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step182819 : Forces 13 101 12 [1,4,0,8,10,9,7,6,0,2,11,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step114858 : Forces 13 101 11 [1,4,0,8,10,9,7,6,0,2,0,3] [] Required := by
  refine splitGap ?_ step182816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182817⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182818⟩, True.intro⟩, step182819⟩, True.intro⟩
  decide +kernel

theorem step114859 : Forces 13 101 11 [1,4,0,8,0,9,7,6,10,2,0,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step114860 : Forces 13 101 11 [1,4,0,8,0,9,7,6,0,2,10,3] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step62072 : Forces 13 101 10 [1,4,0,8,0,9,7,6,0,2,0,3] [] Required := by
  refine splitGap ?_ step114856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114857⟩, True.intro⟩, step114858⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114859⟩, True.intro⟩, step114860⟩, True.intro⟩
  decide +kernel

theorem step62073 : Forces 13 101 10 [1,4,0,8,0,0,7,6,9,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step114861 : Forces 13 101 11 [1,4,0,8,0,0,7,6,0,2,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step114862 : Forces 13 101 11 [1,4,10,8,0,0,7,6,0,2,9,3] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step114863 : Forces 13 101 11 [1,4,0,8,10,0,7,6,0,2,9,3] [] Required := by
  refine priced 11 [(1,p 0x64c4a05a4e44831439882c518828c2),(2,p 0x631818c6),(1,p 0x318c)] ?_
  decide +kernel

theorem step434346 : Forces 13 101 16 [1,4,0,8,0,10,7,6,0,2,9,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step434347 : Forces 13 101 16 [1,4,15,8,0,10,7,6,0,2,9,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step434348 : Forces 13 101 16 [1,4,0,8,15,10,7,6,0,2,9,3] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step434349 : Forces 13 101 16 [1,4,0,8,0,10,7,6,15,2,9,3] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step409139 : Forces 13 101 15 [1,4,0,8,0,10,7,6,0,2,9,3] [] Required := by
  refine splitGap ?_ step434346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434347⟩, True.intro⟩, step434348⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434349⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359105 : Forces 13 101 14 [1,4,0,8,0,10,7,6,0,2,9,3] [] Required := by
  refine advance 9 12 ?_ step409139
  decide +kernel

theorem step270568 : Forces 13 101 13 [1,4,0,8,0,10,7,6,0,2,9,3] [] Required := by
  refine advance 6 8 ?_ step359105
  decide +kernel

theorem step182820 : Forces 13 101 12 [1,4,0,8,0,10,7,6,0,2,9,3] [] Required := by
  refine advance 10 12 ?_ step270568
  decide +kernel

theorem step114864 : Forces 13 101 11 [1,4,0,8,0,10,7,6,0,2,9,3] [] Required := by
  refine advance 9 11 ?_ step182820
  decide +kernel

theorem step114865 : Forces 13 101 11 [1,4,0,8,0,0,7,6,10,2,9,3] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step62074 : Forces 13 101 10 [1,4,0,8,0,0,7,6,0,2,9,3] [] Required := by
  refine splitGap ?_ step114861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114862⟩, True.intro⟩, step114863⟩, step114864⟩, True.intro⟩, True.intro⟩, step114865⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29171 : Forces 13 101 9 [1,4,0,8,0,0,7,6,0,2,0,3] [] Required := by
  refine splitGap ?_ step62069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62070⟩, True.intro⟩, step62071⟩, step62072⟩, True.intro⟩, True.intro⟩, step62073⟩, True.intro⟩, step62074⟩, True.intro⟩
  decide +kernel

theorem step62075 : Forces 13 101 10 [1,4,0,0,8,0,7,6,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step62076 : Forces 13 101 10 [1,4,9,0,8,0,7,6,0,2,0,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step114866 : Forces 13 101 11 [1,4,0,9,8,0,7,6,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step114867 : Forces 13 101 11 [1,4,10,9,8,0,7,6,0,2,0,3] [] Required := by
  refine priced 10000 [(588,p 0x3262d464c4a0524e4483143988),(588,p 0x19316a2e52504473143188),(589,p 0x3262d429291e318a)] ?_
  decide +kernel

theorem step114868 : Forces 13 101 11 [1,4,0,9,8,10,7,6,0,2,0,3] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step114869 : Forces 13 101 11 [1,4,0,9,8,0,7,6,10,2,0,3] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step114870 : Forces 13 101 11 [1,4,0,9,8,0,7,6,0,2,10,3] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step62077 : Forces 13 101 10 [1,4,0,9,8,0,7,6,0,2,0,3] [] Required := by
  refine splitGap ?_ step114866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114867⟩, True.intro⟩, True.intro⟩, step114868⟩, True.intro⟩, True.intro⟩, step114869⟩, True.intro⟩, step114870⟩, True.intro⟩
  decide +kernel

theorem step114871 : Forces 13 101 11 [1,4,0,0,8,9,7,6,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step114872 : Forces 13 101 11 [1,4,10,0,8,9,7,6,0,2,0,3] [] Required := by
  refine priced 16 [(1,p 0x3262d454a4a068a41842082102),(3,p 0xc98b5152928162106)] ?_
  decide +kernel

theorem step182821 : Forces 13 101 12 [1,4,0,10,8,9,7,6,0,2,0,3] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step182822 : Forces 13 101 12 [1,4,11,10,8,9,7,6,0,2,0,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step182823 : Forces 13 101 12 [1,4,0,10,8,9,7,6,11,2,0,3] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step182824 : Forces 13 101 12 [1,4,0,10,8,9,7,6,0,2,11,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step114873 : Forces 13 101 11 [1,4,0,10,8,9,7,6,0,2,0,3] [] Required := by
  refine splitGap ?_ step182821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182822⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182823⟩, True.intro⟩, step182824⟩, True.intro⟩
  decide +kernel

theorem step114874 : Forces 13 101 11 [1,4,0,0,8,9,7,6,10,2,0,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step114875 : Forces 13 101 11 [1,4,0,0,8,9,7,6,0,2,10,3] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step62078 : Forces 13 101 10 [1,4,0,0,8,9,7,6,0,2,0,3] [] Required := by
  refine splitGap ?_ step114871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114872⟩, step114873⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114874⟩, True.intro⟩, step114875⟩, True.intro⟩
  decide +kernel

theorem step62079 : Forces 13 101 10 [1,4,0,0,8,0,7,6,9,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step114876 : Forces 13 101 11 [1,4,0,0,8,0,7,6,0,2,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step114877 : Forces 13 101 11 [1,4,10,0,8,0,7,6,0,2,9,3] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step114878 : Forces 13 101 11 [1,4,0,10,8,0,7,6,0,2,9,3] [] Required := by
  refine priced 11 [(1,p 0x64c4a05a4e44831439882c518828c2),(2,p 0x631818c6),(1,p 0x318c)] ?_
  decide +kernel

theorem step114879 : Forces 13 101 11 [1,4,0,0,8,10,7,6,0,2,9,3] [] Required := by
  refine priced 10000 [(1667,p 0xa94940b1c318818c2),(1666,p 0x992940b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step114880 : Forces 13 101 11 [1,4,0,0,8,0,7,6,10,2,9,3] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step62080 : Forces 13 101 10 [1,4,0,0,8,0,7,6,0,2,9,3] [] Required := by
  refine splitGap ?_ step114876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114877⟩, step114878⟩, True.intro⟩, step114879⟩, True.intro⟩, True.intro⟩, step114880⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29172 : Forces 13 101 9 [1,4,0,0,8,0,7,6,0,2,0,3] [] Required := by
  refine splitGap ?_ step62075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62076⟩, step62077⟩, True.intro⟩, step62078⟩, True.intro⟩, True.intro⟩, step62079⟩, True.intro⟩, step62080⟩, True.intro⟩
  decide +kernel

theorem step62081 : Forces 13 101 10 [1,4,0,0,0,8,7,6,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step62082 : Forces 13 101 10 [1,4,9,0,0,8,7,6,0,2,0,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step114881 : Forces 13 101 11 [1,4,0,9,0,8,7,6,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step114882 : Forces 13 101 11 [1,4,10,9,0,8,7,6,0,2,0,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step182825 : Forces 13 101 12 [1,4,0,9,10,8,7,6,0,2,0,3] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step182826 : Forces 13 101 12 [1,4,11,9,10,8,7,6,0,2,0,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step182827 : Forces 13 101 12 [1,4,0,9,10,8,7,6,11,2,0,3] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step182828 : Forces 13 101 12 [1,4,0,9,10,8,7,6,0,2,11,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step114883 : Forces 13 101 11 [1,4,0,9,10,8,7,6,0,2,0,3] [] Required := by
  refine splitGap ?_ step182825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182826⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182827⟩, True.intro⟩, step182828⟩, True.intro⟩
  decide +kernel

theorem step114884 : Forces 13 101 11 [1,4,0,9,0,8,7,6,10,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step114885 : Forces 13 101 11 [1,4,0,9,0,8,7,6,0,2,10,3] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step62083 : Forces 13 101 10 [1,4,0,9,0,8,7,6,0,2,0,3] [] Required := by
  refine splitGap ?_ step114881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114882⟩, True.intro⟩, step114883⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114884⟩, True.intro⟩, step114885⟩, True.intro⟩
  decide +kernel

theorem step62084 : Forces 13 101 10 [1,4,0,0,9,8,7,6,0,2,0,3] [] Required := by
  refine priced 16 [(1,p 0x19316a326250292714931134518828c2),(2,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step62085 : Forces 13 101 10 [1,4,0,0,0,8,7,6,9,2,0,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step62086 : Forces 13 101 10 [1,4,0,0,0,8,7,6,0,2,9,3] [] Required := by
  refine priced 1 [(1,p 0x94a459218c6)] ?_
  decide +kernel

theorem step29173 : Forces 13 101 9 [1,4,0,0,0,8,7,6,0,2,0,3] [] Required := by
  refine splitGap ?_ step62081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62082⟩, step62083⟩, step62084⟩, True.intro⟩, True.intro⟩, True.intro⟩, step62085⟩, True.intro⟩, step62086⟩, True.intro⟩
  decide +kernel

theorem step29174 : Forces 13 101 9 [1,4,0,0,0,0,7,6,8,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step29175 : Forces 13 101 9 [1,4,0,0,0,0,7,6,0,2,8,3] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step13374 : Forces 13 101 8 [1,4,0,0,0,0,7,6,0,2,0,3] [] Required := by
  refine splitGap ?_ step29169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29170⟩, step29171⟩, step29172⟩, step29173⟩, True.intro⟩, True.intro⟩, step29174⟩, True.intro⟩, step29175⟩, True.intro⟩
  decide +kernel

theorem step13375 : Forces 13 101 8 [1,4,0,0,0,0,0,6,7,2,0,3] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04d344f2c518828c2),(1,p 0x64c5a862d24d13cd24418820c2),(1,p 0x3262d444f34b1c318818c2)] ?_
  decide +kernel

theorem step13376 : Forces 13 101 8 [1,4,0,0,0,0,0,6,0,2,7,3] [] Required := by
  refine priced 5 [(1,p 0x2e525044f34b24318818c2),(1,p 0x79a59218c6),(1,p 0x1e6962108)] ?_
  decide +kernel

theorem step6268 : Forces 13 101 7 [1,4,0,0,0,0,0,0,6,2,0,3] [] Required := by
  refine priced 9999 [(61,p 0x19316a18b49965754f34618830c2),(122,p 0x19316a18b4995d54cf34618830c2),(61,p 0x19316a18b4995d54cf34518828c2),(1036,p 0x19316a18b4954cf3cd24418820c2),(244,p 0x19316a18b4954cf3cb24318818c2),(244,p 0x79a294a)] ?_
  decide +kernel

theorem step6269 : Forces 13 101 7 [1,4,0,0,0,0,0,0,0,2,6,3] [] Required := by
  refine priced 10000 [(833,p 0x6554513cd24418820c2),(834,p 0x5d344f34b1c318818c2),(833,p 0x55144d2cb1c318818c2),(1667,p 0x89e6962108)] ?_
  decide +kernel

theorem step819 : Forces 13 101 5 [1,0,4,0,0,0,0,0,0,2,0,3] [] Required := by
  refine priced 40 [(2,p 0x3262d465955344f1883162882),(1,p 0x3262d465955144d1883162882),(4,p 0x3262d455144f34910830e1882)] ?_
  decide +kernel

theorem step2440 : Forces 13 101 6 [1,0,0,4,0,0,0,0,0,2,0,3] [5] Required := by
  refine priced 18 [(1,p 0x3262d46594d34472905962882),(1,p 0x3262d46534d13c62904922082),(1,p 0x3262d44d344f34529038e1882)] ?_
  decide +kernel

end Pure13L101
