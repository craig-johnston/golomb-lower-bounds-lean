import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38848 : Forces 13 101 9 [1,4,0,0,0,6,0,3,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step81383 : Forces 13 101 10 [1,4,8,0,0,6,0,3,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step81384 : Forces 13 101 10 [1,4,8,9,0,6,0,3,0,7,0,2] [] Required := by
  refine priced 10001 [(476,p 0xc98b51529282641cc3462902946),(1429,p 0xc98b51529282241cc3462902946),(476,p 0x19316a2a5250448398294a)] ?_
  decide +kernel

theorem step142000 : Forces 13 101 11 [1,4,8,0,9,6,0,3,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step142001 : Forces 13 101 11 [1,4,8,10,9,6,0,3,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step142002 : Forces 13 101 11 [1,4,8,0,9,6,10,3,0,7,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step142003 : Forces 13 101 11 [1,4,8,0,9,6,0,3,10,7,0,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step142004 : Forces 13 101 11 [1,4,8,0,9,6,0,3,0,7,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step81385 : Forces 13 101 10 [1,4,8,0,9,6,0,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step142000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step142001⟩, True.intro⟩, True.intro⟩, step142002⟩, True.intro⟩, step142003⟩, True.intro⟩, step142004⟩, True.intro⟩
  decide +kernel

theorem step81386 : Forces 13 101 10 [1,4,8,0,0,6,9,3,0,7,0,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step81387 : Forces 13 101 10 [1,4,8,0,0,6,0,3,9,7,0,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step142005 : Forces 13 101 11 [1,4,8,0,0,6,0,3,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step142006 : Forces 13 101 11 [1,4,8,10,0,6,0,3,0,7,9,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step142007 : Forces 13 101 11 [1,4,8,0,10,6,0,3,0,7,9,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step142008 : Forces 13 101 11 [1,4,8,0,0,6,10,3,0,7,9,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step142009 : Forces 13 101 11 [1,4,8,0,0,6,0,3,10,7,9,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step81388 : Forces 13 101 10 [1,4,8,0,0,6,0,3,0,7,9,2] [] Required := by
  refine splitGap ?_ step142005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step142006⟩, step142007⟩, True.intro⟩, step142008⟩, True.intro⟩, step142009⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38849 : Forces 13 101 9 [1,4,8,0,0,6,0,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step81383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step81384⟩, step81385⟩, True.intro⟩, step81386⟩, True.intro⟩, step81387⟩, True.intro⟩, step81388⟩, True.intro⟩
  decide +kernel

theorem step81389 : Forces 13 101 10 [1,4,0,8,0,6,0,3,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step81390 : Forces 13 101 10 [1,4,9,8,0,6,0,3,0,7,0,2] [] Required := by
  refine priced 10001 [(476,p 0xc98b51529282641cc3462902946),(1429,p 0xc98b51529282241cc3462902946),(476,p 0x19316a2a5250448398294a)] ?_
  decide +kernel

theorem step81391 : Forces 13 101 10 [1,4,0,8,9,6,0,3,0,7,0,2] [] Required := by
  refine priced 9999 [(143,p 0x3262d464c4a0c94730939441c834618830c2),(571,p 0x3262d464c4a0a92730839441c834618830c2),(143,p 0x3262d464c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step142010 : Forces 13 101 11 [1,4,0,8,0,6,9,3,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step142011 : Forces 13 101 11 [1,4,10,8,0,6,9,3,0,7,0,2] [] Required := by
  refine collision 2 4 5 8 18 ?_
  decide +kernel

theorem step142012 : Forces 13 101 11 [1,4,0,8,10,6,9,3,0,7,0,2] [] Required := by
  refine collision 3 5 5 8 18 ?_
  decide +kernel

theorem step142013 : Forces 13 101 11 [1,4,0,8,0,6,9,3,10,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step142014 : Forces 13 101 11 [1,4,0,8,0,6,9,3,0,7,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step81392 : Forces 13 101 10 [1,4,0,8,0,6,9,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step142010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142011⟩, True.intro⟩, step142012⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142013⟩, True.intro⟩, step142014⟩, True.intro⟩
  decide +kernel

theorem step81393 : Forces 13 101 10 [1,4,0,8,0,6,0,3,9,7,0,2] [] Required := by
  refine priced 84 [(1,p 0x3262d4316918b41930e62a494834518828c2),(5,p 0x3262d4316918b41524e622314834518828c2),(4,p 0x3262d4316918b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step142015 : Forces 13 101 11 [1,4,0,8,0,6,0,3,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step142016 : Forces 13 101 11 [1,4,10,8,0,6,0,3,0,7,9,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step142017 : Forces 13 101 11 [1,4,0,8,10,6,0,3,0,7,9,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step142018 : Forces 13 101 11 [1,4,0,8,0,6,10,3,0,7,9,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step142019 : Forces 13 101 11 [1,4,0,8,0,6,0,3,10,7,9,2] [] Required := by
  refine priced 4 [(1,p 0x1120e61a314824318818c2)] ?_
  decide +kernel

theorem step81394 : Forces 13 101 10 [1,4,0,8,0,6,0,3,0,7,9,2] [] Required := by
  refine splitGap ?_ step142015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142016⟩, True.intro⟩, step142017⟩, True.intro⟩, step142018⟩, True.intro⟩, step142019⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38850 : Forces 13 101 9 [1,4,0,8,0,6,0,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step81389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81390⟩, True.intro⟩, step81391⟩, True.intro⟩, step81392⟩, True.intro⟩, step81393⟩, True.intro⟩, step81394⟩, True.intro⟩
  decide +kernel

theorem step81395 : Forces 13 101 10 [1,4,0,0,8,6,0,3,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step81396 : Forces 13 101 10 [1,4,9,0,8,6,0,3,0,7,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step81397 : Forces 13 101 10 [1,4,0,9,8,6,0,3,0,7,0,2] [] Required := by
  refine priced 9999 [(143,p 0x3262d464c4a0c94730939441c834618830c2),(571,p 0x3262d464c4a0a92730839441c834618830c2),(143,p 0x3262d464c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step81398 : Forces 13 101 10 [1,4,0,0,8,6,9,3,0,7,0,2] [] Required := by
  refine priced 8 [(1,p 0xc98b515292812938d24318818c2),(1,p 0x64c5a8a92940d24318818c2)] ?_
  decide +kernel

theorem step81399 : Forces 13 101 10 [1,4,0,0,8,6,0,3,9,7,0,2] [] Required := by
  refine priced 9999 [(444,p 0x3262d4316918b41524e610728d34618830c2),(667,p 0x3262d4316918b41524e610728d2c418820c2)] ?_
  decide +kernel

theorem step142020 : Forces 13 101 11 [1,4,0,0,8,6,0,3,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step142021 : Forces 13 101 11 [1,4,10,0,8,6,0,3,0,7,9,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step142022 : Forces 13 101 11 [1,4,0,10,8,6,0,3,0,7,9,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step142023 : Forces 13 101 11 [1,4,0,0,8,6,10,3,0,7,9,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step142024 : Forces 13 101 11 [1,4,0,0,8,6,0,3,10,7,9,2] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step81400 : Forces 13 101 10 [1,4,0,0,8,6,0,3,0,7,9,2] [] Required := by
  refine splitGap ?_ step142020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142021⟩, step142022⟩, True.intro⟩, True.intro⟩, step142023⟩, True.intro⟩, step142024⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38851 : Forces 13 101 9 [1,4,0,0,8,6,0,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step81395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81396⟩, step81397⟩, True.intro⟩, True.intro⟩, step81398⟩, True.intro⟩, step81399⟩, True.intro⟩, step81400⟩, True.intro⟩
  decide +kernel

theorem step81401 : Forces 13 101 10 [1,4,0,0,0,6,8,3,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step81402 : Forces 13 101 10 [1,4,9,0,0,6,8,3,0,7,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step142025 : Forces 13 101 11 [1,4,0,9,0,6,8,3,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step142026 : Forces 13 101 11 [1,4,10,9,0,6,8,3,0,7,0,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step142027 : Forces 13 101 11 [1,4,0,9,10,6,8,3,0,7,0,2] [] Required := by
  refine priced 10001 [(741,p 0x64c5a8c98940a49c4a4c34518828c2),(370,p 0x3262d454a4a04a4e2c418820c2),(2593,p 0x5ad6)] ?_
  decide +kernel

theorem step142028 : Forces 13 101 11 [1,4,0,9,0,6,8,3,10,7,0,2] [] Required := by
  refine collision 5 8 8 10 17 ?_
  decide +kernel

theorem step142029 : Forces 13 101 11 [1,4,0,9,0,6,8,3,0,7,10,2] [] Required := by
  refine collision 5 8 9 11 17 ?_
  decide +kernel

theorem step81403 : Forces 13 101 10 [1,4,0,9,0,6,8,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step142025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142026⟩, True.intro⟩, step142027⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142028⟩, True.intro⟩, step142029⟩, True.intro⟩
  decide +kernel

theorem step81404 : Forces 13 101 10 [1,4,0,0,9,6,8,3,0,7,0,2] [] Required := by
  refine priced 8 [(1,p 0xc98b515292812938d24318818c2),(1,p 0x64c5a8a92940d24318818c2)] ?_
  decide +kernel

theorem step81405 : Forces 13 101 10 [1,4,0,0,0,6,8,3,9,7,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step81406 : Forces 13 101 10 [1,4,0,0,0,6,8,3,0,7,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step38852 : Forces 13 101 9 [1,4,0,0,0,6,8,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step81401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81402⟩, step81403⟩, step81404⟩, True.intro⟩, True.intro⟩, True.intro⟩, step81405⟩, True.intro⟩, step81406⟩, True.intro⟩
  decide +kernel

theorem step38853 : Forces 13 101 9 [1,4,0,0,0,6,0,3,8,7,0,2] [] Required := by
  refine priced 10001 [(104,p 0x64c5a862d231682a51cc4cd34518828c2),(313,p 0x64c5a862d231682a49cc44d34518828c2),(104,p 0x64c5a862d231682a49cc44d2c418820c2),(729,p 0x64c5a862d231682649cc3cd2c418820c2)] ?_
  decide +kernel

theorem step81407 : Forces 13 101 10 [1,4,0,0,0,6,0,3,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step219919 : Forces 13 101 12 [1,4,9,0,0,6,0,3,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step219920 : Forces 13 101 12 [1,4,9,11,0,6,0,3,0,7,8,2] [] Required := by
  refine priced 4 [(1,p 0xa94941120e61a3148)] ?_
  decide +kernel

theorem step219921 : Forces 13 101 12 [1,4,9,0,11,6,0,3,0,7,8,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step219922 : Forces 13 101 12 [1,4,9,0,0,6,11,3,0,7,8,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step219923 : Forces 13 101 12 [1,4,9,0,0,6,0,3,11,7,8,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step142030 : Forces 13 101 11 [1,4,9,0,0,6,0,3,0,7,8,2] [] Required := by
  refine splitGap ?_ step219919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step219920⟩, step219921⟩, True.intro⟩, step219922⟩, True.intro⟩, step219923⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81408 : Forces 13 101 10 [1,4,9,0,0,6,0,3,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step142030
  decide +kernel

theorem step219924 : Forces 13 101 12 [1,4,0,9,0,6,0,3,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step219925 : Forces 13 101 12 [1,4,11,9,0,6,0,3,0,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step219926 : Forces 13 101 12 [1,4,0,9,11,6,0,3,0,7,8,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step219927 : Forces 13 101 12 [1,4,0,9,0,6,11,3,0,7,8,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step219928 : Forces 13 101 12 [1,4,0,9,0,6,0,3,11,7,8,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step142031 : Forces 13 101 11 [1,4,0,9,0,6,0,3,0,7,8,2] [] Required := by
  refine splitGap ?_ step219924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219925⟩, True.intro⟩, step219926⟩, True.intro⟩, step219927⟩, True.intro⟩, step219928⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81409 : Forces 13 101 10 [1,4,0,9,0,6,0,3,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step142031
  decide +kernel

theorem step81410 : Forces 13 101 10 [1,4,0,0,9,6,0,3,0,7,8,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step81411 : Forces 13 101 10 [1,4,0,0,0,6,9,3,0,7,8,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step81412 : Forces 13 101 10 [1,4,0,0,0,6,0,3,9,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step38854 : Forces 13 101 9 [1,4,0,0,0,6,0,3,0,7,8,2] [] Required := by
  refine splitGap ?_ step81407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81408⟩, step81409⟩, step81410⟩, True.intro⟩, step81411⟩, True.intro⟩, step81412⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17432 : Forces 13 101 8 [1,4,0,0,0,6,0,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step38848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38849⟩, step38850⟩, step38851⟩, True.intro⟩, step38852⟩, True.intro⟩, step38853⟩, True.intro⟩, step38854⟩, True.intro⟩
  decide +kernel

theorem step38855 : Forces 13 101 9 [1,4,0,0,0,6,0,3,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step142032 : Forces 13 101 11 [1,4,8,0,0,6,0,3,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step219929 : Forces 13 101 12 [1,4,8,10,0,6,0,3,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step219930 : Forces 13 101 12 [1,4,8,10,11,6,0,3,0,0,7,2] [] Required := by
  refine priced 10001 [(909,p 0x1964c4a0992730839439c8),(455,p 0x65325282241cc)] ?_
  decide +kernel

theorem step219931 : Forces 13 101 12 [1,4,8,10,0,6,11,3,0,0,7,2] [] Required := by
  refine priced 9999 [(1667,p 0xca64a5025271e2948),(1666,p 0x32992940949c294a)] ?_
  decide +kernel

theorem step440100 : Forces 13 101 16 [1,4,8,10,0,6,0,3,11,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step447575 : Forces 13 101 17 [1,4,8,10,15,6,0,3,11,0,7,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step447576 : Forces 13 101 17 [1,4,8,10,15,6,16,3,11,0,7,2] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step447577 : Forces 13 101 17 [1,4,8,10,15,6,0,3,11,16,7,2] [] Required := by
  refine collision 3 5 9 12 25 ?_
  decide +kernel

theorem step440101 : Forces 13 101 16 [1,4,8,10,15,6,0,3,11,0,7,2] [] Required := by
  refine splitGap ?_ step447575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447576⟩, True.intro⟩, True.intro⟩, step447577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440102 : Forces 13 101 16 [1,4,8,10,0,6,15,3,11,0,7,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step440103 : Forces 13 101 16 [1,4,8,10,0,6,0,3,11,15,7,2] [] Required := by
  refine collision 1 4 9 11 22 ?_
  decide +kernel

theorem step421883 : Forces 13 101 15 [1,4,8,10,0,6,0,3,11,0,7,2] [] Required := by
  refine splitGap ?_ step440100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440101⟩, True.intro⟩, step440102⟩, True.intro⟩, True.intro⟩, step440103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383834 : Forces 13 101 14 [1,4,8,10,0,6,0,3,11,0,7,2] [] Required := by
  refine advance 7 9 ?_ step421883
  decide +kernel

theorem step313151 : Forces 13 101 13 [1,4,8,10,0,6,0,3,11,0,7,2] [] Required := by
  refine advance 0 3 ?_ step383834
  decide +kernel

theorem step219932 : Forces 13 101 12 [1,4,8,10,0,6,0,3,11,0,7,2] [] Required := by
  refine advance 1 3 ?_ step313151
  decide +kernel

theorem step219933 : Forces 13 101 12 [1,4,8,10,0,6,0,3,0,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step142033 : Forces 13 101 11 [1,4,8,10,0,6,0,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step219929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step219930⟩, True.intro⟩, step219931⟩, True.intro⟩, step219932⟩, step219933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219934 : Forces 13 101 12 [1,4,8,0,10,6,0,3,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step219935 : Forces 13 101 12 [1,4,8,11,10,6,0,3,0,0,7,2] [] Required := by
  refine priced 10001 [(909,p 0x1964c4a0992730839439c8),(455,p 0x65325282241cc)] ?_
  decide +kernel

theorem step219936 : Forces 13 101 12 [1,4,8,0,10,6,11,3,0,0,7,2] [] Required := by
  refine priced 2 [(1,p 0x154c94a02108),(1,p 0xa5282108)] ?_
  decide +kernel

theorem step219937 : Forces 13 101 12 [1,4,8,0,10,6,0,3,11,0,7,2] [] Required := by
  refine priced 2 [(1,p 0x14a50839c2108),(1,p 0xa5282108)] ?_
  decide +kernel

theorem step421884 : Forces 13 101 15 [1,4,8,0,10,6,0,3,0,11,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step440104 : Forces 13 101 16 [1,4,8,14,10,6,0,3,0,11,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step440105 : Forces 13 101 16 [1,4,8,14,10,6,15,3,0,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step440106 : Forces 13 101 16 [1,4,8,14,10,6,0,3,15,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step421885 : Forces 13 101 15 [1,4,8,14,10,6,0,3,0,11,7,2] [] Required := by
  refine splitGap ?_ step440104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440105⟩, True.intro⟩, step440106⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421886 : Forces 13 101 15 [1,4,8,0,10,6,14,3,0,11,7,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step440107 : Forces 13 101 16 [1,4,8,0,10,6,0,3,14,11,7,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step440108 : Forces 13 101 16 [1,4,8,15,10,6,0,3,14,11,7,2] [] Required := by
  refine collision 3 5 8 10 25 ?_
  decide +kernel

theorem step440109 : Forces 13 101 16 [1,4,8,0,10,6,15,3,14,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step421887 : Forces 13 101 15 [1,4,8,0,10,6,0,3,14,11,7,2] [] Required := by
  refine splitGap ?_ step440107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440108⟩, True.intro⟩, True.intro⟩, step440109⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383835 : Forces 13 101 14 [1,4,8,0,10,6,0,3,0,11,7,2] [] Required := by
  refine splitGap ?_ step421884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step421885⟩, True.intro⟩, True.intro⟩, step421886⟩, True.intro⟩, step421887⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313152 : Forces 13 101 13 [1,4,8,0,10,6,0,3,0,11,7,2] [] Required := by
  refine advance 0 3 ?_ step383835
  decide +kernel

theorem step219938 : Forces 13 101 12 [1,4,8,0,10,6,0,3,0,11,7,2] [] Required := by
  refine advance 1 3 ?_ step313152
  decide +kernel

theorem step142034 : Forces 13 101 11 [1,4,8,0,10,6,0,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step219934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step219935⟩, True.intro⟩, True.intro⟩, step219936⟩, True.intro⟩, step219937⟩, step219938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142035 : Forces 13 101 11 [1,4,8,0,0,6,10,3,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step142036 : Forces 13 101 11 [1,4,8,0,0,6,0,3,10,0,7,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step219939 : Forces 13 101 12 [1,4,8,0,0,6,0,3,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step219940 : Forces 13 101 12 [1,4,8,11,0,6,0,3,0,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step219941 : Forces 13 101 12 [1,4,8,0,11,6,0,3,0,10,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step219942 : Forces 13 101 12 [1,4,8,0,0,6,11,3,0,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step219943 : Forces 13 101 12 [1,4,8,0,0,6,0,3,11,10,7,2] [] Required := by
  refine priced 10000 [(1111,p 0x1320e61e58841842082102),(1111,p 0x111ce61a2108),(3334,p 0x162108)] ?_
  decide +kernel

theorem step142037 : Forces 13 101 11 [1,4,8,0,0,6,0,3,0,10,7,2] [] Required := by
  refine splitGap ?_ step219939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step219940⟩, step219941⟩, True.intro⟩, step219942⟩, True.intro⟩, step219943⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81413 : Forces 13 101 10 [1,4,8,0,0,6,0,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step142032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step142033⟩, step142034⟩, True.intro⟩, step142035⟩, True.intro⟩, step142036⟩, step142037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38856 : Forces 13 101 9 [1,4,8,0,0,6,0,3,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step81413
  decide +kernel

theorem step142038 : Forces 13 101 11 [1,4,0,8,0,6,0,3,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step219944 : Forces 13 101 12 [1,4,10,8,0,6,0,3,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step219945 : Forces 13 101 12 [1,4,10,8,11,6,0,3,0,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step219946 : Forces 13 101 12 [1,4,10,8,0,6,11,3,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step219947 : Forces 13 101 12 [1,4,10,8,0,6,0,3,11,0,7,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step219948 : Forces 13 101 12 [1,4,10,8,0,6,0,3,0,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step142039 : Forces 13 101 11 [1,4,10,8,0,6,0,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step219944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step219945⟩, True.intro⟩, step219946⟩, True.intro⟩, step219947⟩, step219948⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219949 : Forces 13 101 12 [1,4,0,8,10,6,0,3,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step219950 : Forces 13 101 12 [1,4,11,8,10,6,0,3,0,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step313153 : Forces 13 101 13 [1,4,0,8,10,6,11,3,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step313154 : Forces 13 101 13 [1,4,12,8,10,6,11,3,0,0,7,2] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step313155 : Forces 13 101 13 [1,4,0,8,10,6,11,3,12,0,7,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520528e34618830c2),(2,p 0xc98a48c520528e34518828c2),(2,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step383836 : Forces 13 101 14 [1,4,0,8,10,6,11,3,0,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step383837 : Forces 13 101 14 [1,4,13,8,10,6,11,3,0,12,7,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step383838 : Forces 13 101 14 [1,4,0,8,10,6,11,3,13,12,7,2] [] Required := by
  refine collision 3 7 7 11 35 ?_
  decide +kernel

theorem step313156 : Forces 13 101 13 [1,4,0,8,10,6,11,3,0,12,7,2] [] Required := by
  refine splitGap ?_ step383836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383837⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383838⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219951 : Forces 13 101 12 [1,4,0,8,10,6,11,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step313153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313154⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313155⟩, step313156⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313157 : Forces 13 101 13 [1,4,0,8,10,6,0,3,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step313158 : Forces 13 101 13 [1,4,12,8,10,6,0,3,11,0,7,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step313159 : Forces 13 101 13 [1,4,0,8,10,6,12,3,11,0,7,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step383839 : Forces 13 101 14 [1,4,0,8,10,6,0,3,11,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step383840 : Forces 13 101 14 [1,4,13,8,10,6,0,3,11,12,7,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step383841 : Forces 13 101 14 [1,4,0,8,10,6,13,3,11,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step313160 : Forces 13 101 13 [1,4,0,8,10,6,0,3,11,12,7,2] [] Required := by
  refine splitGap ?_ step383839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383840⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383841⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219952 : Forces 13 101 12 [1,4,0,8,10,6,0,3,11,0,7,2] [] Required := by
  refine splitGap ?_ step313157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313158⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313159⟩, True.intro⟩, True.intro⟩, step313160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219953 : Forces 13 101 12 [1,4,0,8,10,6,0,3,0,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step142040 : Forces 13 101 11 [1,4,0,8,10,6,0,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step219949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219950⟩, True.intro⟩, True.intro⟩, True.intro⟩, step219951⟩, True.intro⟩, step219952⟩, step219953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219954 : Forces 13 101 12 [1,4,0,8,0,6,10,3,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step219955 : Forces 13 101 12 [1,4,11,8,0,6,10,3,0,0,7,2] [] Required := by
  refine collision 2 4 5 8 19 ?_
  decide +kernel

theorem step219956 : Forces 13 101 12 [1,4,0,8,11,6,10,3,0,0,7,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step313161 : Forces 13 101 13 [1,4,0,8,0,6,10,3,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step313162 : Forces 13 101 13 [1,4,12,8,0,6,10,3,11,0,7,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step313163 : Forces 13 101 13 [1,4,0,8,12,6,10,3,11,0,7,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520528e34618830c2),(2,p 0xc98a48c520528e34518828c2),(2,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step313164 : Forces 13 101 13 [1,4,0,8,0,6,10,3,11,12,7,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step219957 : Forces 13 101 12 [1,4,0,8,0,6,10,3,11,0,7,2] [] Required := by
  refine splitGap ?_ step313161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313162⟩, True.intro⟩, step313163⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313164⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313165 : Forces 13 101 13 [1,4,0,8,0,6,10,3,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step313166 : Forces 13 101 13 [1,4,12,8,0,6,10,3,0,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step313167 : Forces 13 101 13 [1,4,0,8,12,6,10,3,0,11,7,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step313168 : Forces 13 101 13 [1,4,0,8,0,6,10,3,12,11,7,2] [] Required := by
  refine priced 10001 [(471,p 0x22414834518828c2),(117,p 0x1e39482c518820c2),(118,p 0x1e39482c418820c2),(235,p 0x1e314824418820c2),(353,p 0x1a314824418820c2)] ?_
  decide +kernel

theorem step219958 : Forces 13 101 12 [1,4,0,8,0,6,10,3,0,11,7,2] [] Required := by
  refine splitGap ?_ step313165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313166⟩, True.intro⟩, step313167⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313168⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142041 : Forces 13 101 11 [1,4,0,8,0,6,10,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step219954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219955⟩, True.intro⟩, step219956⟩, True.intro⟩, True.intro⟩, True.intro⟩, step219957⟩, step219958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219959 : Forces 13 101 12 [1,4,0,8,0,6,0,3,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step313169 : Forces 13 101 13 [1,4,11,8,0,6,0,3,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step313170 : Forces 13 101 13 [1,4,11,8,12,6,0,3,10,0,7,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520a92730939441c8),(2,p 0xc98a48c520a92730839439c8),(2,p 0x64c524629054939841ca)] ?_
  decide +kernel

theorem step313171 : Forces 13 101 13 [1,4,11,8,0,6,12,3,10,0,7,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step313172 : Forces 13 101 13 [1,4,11,8,0,6,0,3,10,12,7,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step219960 : Forces 13 101 12 [1,4,11,8,0,6,0,3,10,0,7,2] [] Required := by
  refine splitGap ?_ step313169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313170⟩, True.intro⟩, step313171⟩, True.intro⟩, True.intro⟩, step313172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313173 : Forces 13 101 13 [1,4,0,8,11,6,0,3,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step313174 : Forces 13 101 13 [1,4,12,8,11,6,0,3,10,0,7,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step313175 : Forces 13 101 13 [1,4,0,8,11,6,12,3,10,0,7,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step313176 : Forces 13 101 13 [1,4,0,8,11,6,0,3,10,12,7,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step219961 : Forces 13 101 12 [1,4,0,8,11,6,0,3,10,0,7,2] [] Required := by
  refine splitGap ?_ step313173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313174⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313175⟩, True.intro⟩, True.intro⟩, step313176⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313177 : Forces 13 101 13 [1,4,0,8,0,6,11,3,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step313178 : Forces 13 101 13 [1,4,12,8,0,6,11,3,10,0,7,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step313179 : Forces 13 101 13 [1,4,0,8,12,6,11,3,10,0,7,2] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step313180 : Forces 13 101 13 [1,4,0,8,0,6,11,3,10,12,7,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step219962 : Forces 13 101 12 [1,4,0,8,0,6,11,3,10,0,7,2] [] Required := by
  refine splitGap ?_ step313177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313178⟩, True.intro⟩, step313179⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313181 : Forces 13 101 13 [1,4,0,8,0,6,0,3,10,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step313182 : Forces 13 101 13 [1,4,12,8,0,6,0,3,10,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step313183 : Forces 13 101 13 [1,4,0,8,12,6,0,3,10,11,7,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step313184 : Forces 13 101 13 [1,4,0,8,0,6,12,3,10,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step219963 : Forces 13 101 12 [1,4,0,8,0,6,0,3,10,11,7,2] [] Required := by
  refine splitGap ?_ step313181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313182⟩, True.intro⟩, step313183⟩, True.intro⟩, step313184⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142042 : Forces 13 101 11 [1,4,0,8,0,6,0,3,10,0,7,2] [] Required := by
  refine splitGap ?_ step219959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219960⟩, True.intro⟩, step219961⟩, True.intro⟩, step219962⟩, True.intro⟩, True.intro⟩, step219963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219964 : Forces 13 101 12 [1,4,0,8,0,6,0,3,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step219965 : Forces 13 101 12 [1,4,11,8,0,6,0,3,0,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step219966 : Forces 13 101 12 [1,4,0,8,11,6,0,3,0,10,7,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step219967 : Forces 13 101 12 [1,4,0,8,0,6,11,3,0,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step313185 : Forces 13 101 13 [1,4,0,8,0,6,0,3,11,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step313186 : Forces 13 101 13 [1,4,12,8,0,6,0,3,11,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step383842 : Forces 13 101 14 [1,4,0,8,12,6,0,3,11,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step383843 : Forces 13 101 14 [1,4,13,8,12,6,0,3,11,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step383844 : Forces 13 101 14 [1,4,0,8,12,6,13,3,11,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step313187 : Forces 13 101 13 [1,4,0,8,12,6,0,3,11,10,7,2] [] Required := by
  refine splitGap ?_ step383842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383843⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383844⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313188 : Forces 13 101 13 [1,4,0,8,0,6,12,3,11,10,7,2] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step219968 : Forces 13 101 12 [1,4,0,8,0,6,0,3,11,10,7,2] [] Required := by
  refine splitGap ?_ step313185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313186⟩, True.intro⟩, step313187⟩, True.intro⟩, step313188⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142043 : Forces 13 101 11 [1,4,0,8,0,6,0,3,0,10,7,2] [] Required := by
  refine splitGap ?_ step219964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219965⟩, True.intro⟩, step219966⟩, True.intro⟩, step219967⟩, True.intro⟩, step219968⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81414 : Forces 13 101 10 [1,4,0,8,0,6,0,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step142038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142039⟩, True.intro⟩, step142040⟩, True.intro⟩, step142041⟩, True.intro⟩, step142042⟩, step142043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38857 : Forces 13 101 9 [1,4,0,8,0,6,0,3,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step81414
  decide +kernel

theorem step142044 : Forces 13 101 11 [1,4,0,0,8,6,0,3,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step142045 : Forces 13 101 11 [1,4,10,0,8,6,0,3,0,0,7,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step219969 : Forces 13 101 12 [1,4,0,10,8,6,0,3,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step219970 : Forces 13 101 12 [1,4,11,10,8,6,0,3,0,0,7,2] [] Required := by
  refine priced 10001 [(909,p 0x1964c4a0992730839439c8),(455,p 0x65325282241cc)] ?_
  decide +kernel

theorem step219971 : Forces 13 101 12 [1,4,0,10,8,6,11,3,0,0,7,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step219972 : Forces 13 101 12 [1,4,0,10,8,6,0,3,11,0,7,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step219973 : Forces 13 101 12 [1,4,0,10,8,6,0,3,0,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step142046 : Forces 13 101 11 [1,4,0,10,8,6,0,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step219969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219970⟩, True.intro⟩, True.intro⟩, True.intro⟩, step219971⟩, True.intro⟩, step219972⟩, step219973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219974 : Forces 13 101 12 [1,4,0,0,8,6,10,3,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step219975 : Forces 13 101 12 [1,4,11,0,8,6,10,3,0,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step219976 : Forces 13 101 12 [1,4,0,11,8,6,10,3,0,0,7,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step219977 : Forces 13 101 12 [1,4,0,0,8,6,10,3,11,0,7,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step313189 : Forces 13 101 13 [1,4,0,0,8,6,10,3,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step313190 : Forces 13 101 13 [1,4,12,0,8,6,10,3,0,11,7,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step313191 : Forces 13 101 13 [1,4,0,12,8,6,10,3,0,11,7,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step313192 : Forces 13 101 13 [1,4,0,0,8,6,10,3,12,11,7,2] [] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step219978 : Forces 13 101 12 [1,4,0,0,8,6,10,3,0,11,7,2] [] Required := by
  refine splitGap ?_ step313189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313190⟩, step313191⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313192⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142047 : Forces 13 101 11 [1,4,0,0,8,6,10,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step219974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219975⟩, step219976⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step219977⟩, step219978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219979 : Forces 13 101 12 [1,4,0,0,8,6,0,3,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step313193 : Forces 13 101 13 [1,4,11,0,8,6,0,3,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step313194 : Forces 13 101 13 [1,4,11,12,8,6,0,3,10,0,7,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520a92730939441c8),(2,p 0xc98a48c520a92730839439c8),(2,p 0x64c524629054939841ca)] ?_
  decide +kernel

theorem step313195 : Forces 13 101 13 [1,4,11,0,8,6,12,3,10,0,7,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step450068 : Forces 13 101 18 [1,4,11,0,8,6,0,3,10,12,7,2] [17] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step450069 : Forces 13 101 18 [1,4,11,17,8,6,0,3,10,12,7,2] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step450070 : Forces 13 101 18 [1,4,11,0,8,6,17,3,10,12,7,2] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step447578 : Forces 13 101 17 [1,4,11,0,8,6,0,3,10,12,7,2] [] Required := by
  refine splitGap ?_ step450068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450069⟩, True.intro⟩, True.intro⟩, step450070⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440110 : Forces 13 101 16 [1,4,11,0,8,6,0,3,10,12,7,2] [] Required := by
  refine advance 0 3 ?_ step447578
  decide +kernel

theorem step421888 : Forces 13 101 15 [1,4,11,0,8,6,0,3,10,12,7,2] [] Required := by
  refine advance 1 3 ?_ step440110
  decide +kernel

theorem step383845 : Forces 13 101 14 [1,4,11,0,8,6,0,3,10,12,7,2] [] Required := by
  refine advance 4 6 ?_ step421888
  decide +kernel

theorem step313196 : Forces 13 101 13 [1,4,11,0,8,6,0,3,10,12,7,2] [] Required := by
  refine advance 7 9 ?_ step383845
  decide +kernel

theorem step219980 : Forces 13 101 12 [1,4,11,0,8,6,0,3,10,0,7,2] [] Required := by
  refine splitGap ?_ step313193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step313194⟩, True.intro⟩, True.intro⟩, step313195⟩, True.intro⟩, True.intro⟩, step313196⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313197 : Forces 13 101 13 [1,4,0,11,8,6,0,3,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step313198 : Forces 13 101 13 [1,4,12,11,8,6,0,3,10,0,7,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520a92730939441c8),(2,p 0xc98a48c520a92730839439c8),(2,p 0x64c524629054939841ca)] ?_
  decide +kernel

theorem step313199 : Forces 13 101 13 [1,4,0,11,8,6,12,3,10,0,7,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step313200 : Forces 13 101 13 [1,4,0,11,8,6,0,3,10,12,7,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step219981 : Forces 13 101 12 [1,4,0,11,8,6,0,3,10,0,7,2] [] Required := by
  refine splitGap ?_ step313197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313198⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313199⟩, True.intro⟩, True.intro⟩, step313200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219982 : Forces 13 101 12 [1,4,0,0,8,6,11,3,10,0,7,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step313201 : Forces 13 101 13 [1,4,0,0,8,6,0,3,10,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step440111 : Forces 13 101 16 [1,4,12,0,8,6,0,3,10,11,7,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step440112 : Forces 13 101 16 [1,4,12,15,8,6,0,3,10,11,7,2] [] Required := by
  refine collision 1 4 7 11 31 ?_
  decide +kernel

theorem step440113 : Forces 13 101 16 [1,4,12,0,8,6,15,3,10,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step421889 : Forces 13 101 15 [1,4,12,0,8,6,0,3,10,11,7,2] [] Required := by
  refine splitGap ?_ step440111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440112⟩, True.intro⟩, True.intro⟩, step440113⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383846 : Forces 13 101 14 [1,4,12,0,8,6,0,3,10,11,7,2] [] Required := by
  refine advance 4 6 ?_ step421889
  decide +kernel

theorem step313202 : Forces 13 101 13 [1,4,12,0,8,6,0,3,10,11,7,2] [] Required := by
  refine advance 7 9 ?_ step383846
  decide +kernel

theorem step313203 : Forces 13 101 13 [1,4,0,12,8,6,0,3,10,11,7,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step313204 : Forces 13 101 13 [1,4,0,0,8,6,12,3,10,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step219983 : Forces 13 101 12 [1,4,0,0,8,6,0,3,10,11,7,2] [] Required := by
  refine splitGap ?_ step313201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313202⟩, step313203⟩, True.intro⟩, True.intro⟩, step313204⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142048 : Forces 13 101 11 [1,4,0,0,8,6,0,3,10,0,7,2] [] Required := by
  refine splitGap ?_ step219979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219980⟩, step219981⟩, True.intro⟩, True.intro⟩, step219982⟩, True.intro⟩, True.intro⟩, step219983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219984 : Forces 13 101 12 [1,4,0,0,8,6,0,3,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step313205 : Forces 13 101 13 [1,4,11,0,8,6,0,3,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step383847 : Forces 13 101 14 [1,4,11,12,8,6,0,3,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step383848 : Forces 13 101 14 [1,4,11,12,8,6,13,3,0,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step383849 : Forces 13 101 14 [1,4,11,12,8,6,0,3,13,10,7,2] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step313206 : Forces 13 101 13 [1,4,11,12,8,6,0,3,0,10,7,2] [] Required := by
  refine splitGap ?_ step383847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383848⟩, True.intro⟩, step383849⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313207 : Forces 13 101 13 [1,4,11,0,8,6,12,3,0,10,7,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step313208 : Forces 13 101 13 [1,4,11,0,8,6,0,3,12,10,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step219985 : Forces 13 101 12 [1,4,11,0,8,6,0,3,0,10,7,2] [] Required := by
  refine splitGap ?_ step313205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step313206⟩, True.intro⟩, True.intro⟩, step313207⟩, True.intro⟩, step313208⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219986 : Forces 13 101 12 [1,4,0,11,8,6,0,3,0,10,7,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step219987 : Forces 13 101 12 [1,4,0,0,8,6,11,3,0,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step219988 : Forces 13 101 12 [1,4,0,0,8,6,0,3,11,10,7,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step142049 : Forces 13 101 11 [1,4,0,0,8,6,0,3,0,10,7,2] [] Required := by
  refine splitGap ?_ step219984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219985⟩, step219986⟩, True.intro⟩, True.intro⟩, step219987⟩, True.intro⟩, step219988⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81415 : Forces 13 101 10 [1,4,0,0,8,6,0,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step142044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142045⟩, step142046⟩, True.intro⟩, True.intro⟩, step142047⟩, True.intro⟩, step142048⟩, step142049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38858 : Forces 13 101 9 [1,4,0,0,8,6,0,3,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step81415
  decide +kernel

end Pure13L101
