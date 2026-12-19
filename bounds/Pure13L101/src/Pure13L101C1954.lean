import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step46695 : Forces 13 101 9 [3,1,0,6,0,0,0,5,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step46696 : Forces 13 101 9 [3,1,8,6,0,0,0,5,0,0,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step160466 : Forces 13 101 11 [3,1,0,6,8,0,0,5,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step160467 : Forces 13 101 11 [3,1,10,6,8,0,0,5,0,0,7,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step160468 : Forces 13 101 11 [3,1,0,6,8,10,0,5,0,0,7,2] [] Required := by
  refine priced 33 [(2,p 0x1964c4a0a92730839441c834618830c2),(1,p 0x1964c4a0a92730839441c82c518828c2)] ?_
  decide +kernel

theorem step245013 : Forces 13 101 12 [3,1,0,6,8,0,10,5,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step245014 : Forces 13 101 12 [3,1,11,6,8,0,10,5,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step245015 : Forces 13 101 12 [3,1,0,6,8,11,10,5,0,0,7,2] [] Required := by
  refine priced 11 [(1,p 0x32c98940a49c4a4c34618828c2)] ?_
  decide +kernel

theorem step245016 : Forces 13 101 12 [3,1,0,6,8,0,10,5,11,0,7,2] [] Required := by
  refine priced 10000 [(135,p 0xc98a48c520528e4c9314418834618828c2),(676,p 0xc98a48c520528e4c831439882c518828c2),(270,p 0x64c524529044831439882c518828c2)] ?_
  decide +kernel

theorem step341027 : Forces 13 101 13 [3,1,0,6,8,0,10,5,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step341028 : Forces 13 101 13 [3,1,12,6,8,0,10,5,0,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step341029 : Forces 13 101 13 [3,1,0,6,8,12,10,5,0,11,7,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step341030 : Forces 13 101 13 [3,1,0,6,8,0,10,5,12,11,7,2] [] Required := by
  refine priced 28 [(1,p 0x4c831441882c518828c2),(2,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step245017 : Forces 13 101 12 [3,1,0,6,8,0,10,5,0,11,7,2] [] Required := by
  refine splitGap ?_ step341027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341028⟩, True.intro⟩, True.intro⟩, step341029⟩, True.intro⟩, True.intro⟩, step341030⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160469 : Forces 13 101 11 [3,1,0,6,8,0,10,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step245013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245014⟩, True.intro⟩, True.intro⟩, step245015⟩, True.intro⟩, True.intro⟩, step245016⟩, step245017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160470 : Forces 13 101 11 [3,1,0,6,8,0,0,5,10,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step245018 : Forces 13 101 12 [3,1,0,6,8,0,0,5,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step245019 : Forces 13 101 12 [3,1,11,6,8,0,0,5,0,10,7,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step245020 : Forces 13 101 12 [3,1,0,6,8,11,0,5,0,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step341031 : Forces 13 101 13 [3,1,0,6,8,0,11,5,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step341032 : Forces 13 101 13 [3,1,12,6,8,0,11,5,0,10,7,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step399797 : Forces 13 101 14 [3,1,0,6,8,12,11,5,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step399798 : Forces 13 101 14 [3,1,13,6,8,12,11,5,0,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step399799 : Forces 13 101 14 [3,1,0,6,8,12,11,5,13,10,7,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step341033 : Forces 13 101 13 [3,1,0,6,8,12,11,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step399797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399798⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399799⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341034 : Forces 13 101 13 [3,1,0,6,8,0,11,5,12,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step245021 : Forces 13 101 12 [3,1,0,6,8,0,11,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step341031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341032⟩, True.intro⟩, True.intro⟩, step341033⟩, True.intro⟩, True.intro⟩, step341034⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245022 : Forces 13 101 12 [3,1,0,6,8,0,0,5,11,10,7,2] [] Required := by
  refine priced 10001 [(769,p 0x154c831439882c518828c2),(385,p 0x1344731431882c518820c2)] ?_
  decide +kernel

theorem step160471 : Forces 13 101 11 [3,1,0,6,8,0,0,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step245018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245019⟩, True.intro⟩, True.intro⟩, step245020⟩, step245021⟩, True.intro⟩, step245022⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95823 : Forces 13 101 10 [3,1,0,6,8,0,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step160466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160467⟩, True.intro⟩, True.intro⟩, step160468⟩, step160469⟩, True.intro⟩, step160470⟩, step160471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46697 : Forces 13 101 9 [3,1,0,6,8,0,0,5,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step95823
  decide +kernel

theorem step160472 : Forces 13 101 11 [3,1,0,6,0,8,0,5,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step160473 : Forces 13 101 11 [3,1,10,6,0,8,0,5,0,0,7,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step245023 : Forces 13 101 12 [3,1,0,6,10,8,0,5,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step245024 : Forces 13 101 12 [3,1,11,6,10,8,0,5,0,0,7,2] [] Required := by
  refine collision 1 4 4 6 18 ?_
  decide +kernel

theorem step245025 : Forces 13 101 12 [3,1,0,6,10,8,11,5,0,0,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step245026 : Forces 13 101 12 [3,1,0,6,10,8,0,5,11,0,7,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step245027 : Forces 13 101 12 [3,1,0,6,10,8,0,5,0,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step160474 : Forces 13 101 11 [3,1,0,6,10,8,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step245023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245024⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245025⟩, True.intro⟩, step245026⟩, step245027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245028 : Forces 13 101 12 [3,1,0,6,0,8,10,5,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step245029 : Forces 13 101 12 [3,1,11,6,0,8,10,5,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step341035 : Forces 13 101 13 [3,1,0,6,11,8,10,5,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step341036 : Forces 13 101 13 [3,1,12,6,11,8,10,5,0,0,7,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step341037 : Forces 13 101 13 [3,1,0,6,11,8,10,5,12,0,7,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step341038 : Forces 13 101 13 [3,1,0,6,11,8,10,5,0,12,7,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step245030 : Forces 13 101 12 [3,1,0,6,11,8,10,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step341035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341036⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341037⟩, step341038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341039 : Forces 13 101 13 [3,1,0,6,0,8,10,5,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step341040 : Forces 13 101 13 [3,1,12,6,0,8,10,5,11,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step341041 : Forces 13 101 13 [3,1,0,6,12,8,10,5,11,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step341042 : Forces 13 101 13 [3,1,0,6,0,8,10,5,11,12,7,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step245031 : Forces 13 101 12 [3,1,0,6,0,8,10,5,11,0,7,2] [] Required := by
  refine splitGap ?_ step341039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341040⟩, True.intro⟩, step341041⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245032 : Forces 13 101 12 [3,1,0,6,0,8,10,5,0,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step160475 : Forces 13 101 11 [3,1,0,6,0,8,10,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step245028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245029⟩, True.intro⟩, step245030⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245031⟩, step245032⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245033 : Forces 13 101 12 [3,1,0,6,0,8,0,5,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step245034 : Forces 13 101 12 [3,1,11,6,0,8,0,5,10,0,7,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step341043 : Forces 13 101 13 [3,1,0,6,11,8,0,5,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step341044 : Forces 13 101 13 [3,1,12,6,11,8,0,5,10,0,7,2] [] Required := by
  refine collision 1 4 4 6 19 ?_
  decide +kernel

theorem step341045 : Forces 13 101 13 [3,1,0,6,11,8,12,5,10,0,7,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step341046 : Forces 13 101 13 [3,1,0,6,11,8,0,5,10,12,7,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step245035 : Forces 13 101 12 [3,1,0,6,11,8,0,5,10,0,7,2] [] Required := by
  refine splitGap ?_ step341043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341044⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341045⟩, True.intro⟩, True.intro⟩, step341046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341047 : Forces 13 101 13 [3,1,0,6,0,8,11,5,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step341048 : Forces 13 101 13 [3,1,12,6,0,8,11,5,10,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step341049 : Forces 13 101 13 [3,1,0,6,12,8,11,5,10,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step341050 : Forces 13 101 13 [3,1,0,6,0,8,11,5,10,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step245036 : Forces 13 101 12 [3,1,0,6,0,8,11,5,10,0,7,2] [] Required := by
  refine splitGap ?_ step341047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341048⟩, True.intro⟩, step341049⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341051 : Forces 13 101 13 [3,1,0,6,0,8,0,5,10,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step341052 : Forces 13 101 13 [3,1,12,6,0,8,0,5,10,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step341053 : Forces 13 101 13 [3,1,0,6,12,8,0,5,10,11,7,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step341054 : Forces 13 101 13 [3,1,0,6,0,8,12,5,10,11,7,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step245037 : Forces 13 101 12 [3,1,0,6,0,8,0,5,10,11,7,2] [] Required := by
  refine splitGap ?_ step341051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341052⟩, True.intro⟩, step341053⟩, True.intro⟩, step341054⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160476 : Forces 13 101 11 [3,1,0,6,0,8,0,5,10,0,7,2] [] Required := by
  refine splitGap ?_ step245033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245034⟩, True.intro⟩, step245035⟩, True.intro⟩, step245036⟩, True.intro⟩, True.intro⟩, step245037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245038 : Forces 13 101 12 [3,1,0,6,0,8,0,5,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step245039 : Forces 13 101 12 [3,1,11,6,0,8,0,5,0,10,7,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step245040 : Forces 13 101 12 [3,1,0,6,11,8,0,5,0,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step245041 : Forces 13 101 12 [3,1,0,6,0,8,11,5,0,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step341055 : Forces 13 101 13 [3,1,0,6,0,8,0,5,11,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step341056 : Forces 13 101 13 [3,1,12,6,0,8,0,5,11,10,7,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step341057 : Forces 13 101 13 [3,1,0,6,12,8,0,5,11,10,7,2] [] Required := by
  refine collision 3 6 7 10 26 ?_
  decide +kernel

theorem step341058 : Forces 13 101 13 [3,1,0,6,0,8,12,5,11,10,7,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step245042 : Forces 13 101 12 [3,1,0,6,0,8,0,5,11,10,7,2] [] Required := by
  refine splitGap ?_ step341055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341056⟩, True.intro⟩, step341057⟩, True.intro⟩, step341058⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160477 : Forces 13 101 11 [3,1,0,6,0,8,0,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step245038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245039⟩, True.intro⟩, step245040⟩, True.intro⟩, step245041⟩, True.intro⟩, step245042⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95824 : Forces 13 101 10 [3,1,0,6,0,8,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step160472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160473⟩, True.intro⟩, step160474⟩, True.intro⟩, step160475⟩, True.intro⟩, step160476⟩, step160477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46698 : Forces 13 101 9 [3,1,0,6,0,8,0,5,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step95824
  decide +kernel

theorem step160478 : Forces 13 101 11 [3,1,0,6,0,0,8,5,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step160479 : Forces 13 101 11 [3,1,10,6,0,0,8,5,0,0,7,2] [] Required := by
  refine priced 3 [(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step245043 : Forces 13 101 12 [3,1,0,6,10,0,8,5,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step245044 : Forces 13 101 12 [3,1,11,6,10,0,8,5,0,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step341059 : Forces 13 101 13 [3,1,0,6,10,11,8,5,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step341060 : Forces 13 101 13 [3,1,12,6,10,11,8,5,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step341061 : Forces 13 101 13 [3,1,0,6,10,11,8,5,12,0,7,2] [] Required := by
  refine priced 28 [(2,p 0xc98a48c520528e2c518828c2),(1,p 0xc98a48a520528e2c518828c2)] ?_
  decide +kernel

theorem step341062 : Forces 13 101 13 [3,1,0,6,10,11,8,5,0,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step245045 : Forces 13 101 12 [3,1,0,6,10,11,8,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step341059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341060⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341061⟩, step341062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245046 : Forces 13 101 12 [3,1,0,6,10,0,8,5,11,0,7,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step341063 : Forces 13 101 13 [3,1,0,6,10,0,8,5,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step341064 : Forces 13 101 13 [3,1,12,6,10,0,8,5,0,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step341065 : Forces 13 101 13 [3,1,0,6,10,12,8,5,0,11,7,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step341066 : Forces 13 101 13 [3,1,0,6,10,0,8,5,12,11,7,2] [] Required := by
  refine priced 28 [(1,p 0x4c831441882c518828c2),(2,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step245047 : Forces 13 101 12 [3,1,0,6,10,0,8,5,0,11,7,2] [] Required := by
  refine splitGap ?_ step341063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341064⟩, True.intro⟩, True.intro⟩, step341065⟩, True.intro⟩, True.intro⟩, step341066⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160480 : Forces 13 101 11 [3,1,0,6,10,0,8,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step245043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245044⟩, True.intro⟩, True.intro⟩, step245045⟩, True.intro⟩, True.intro⟩, step245046⟩, step245047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245048 : Forces 13 101 12 [3,1,0,6,0,10,8,5,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step245049 : Forces 13 101 12 [3,1,11,6,0,10,8,5,0,0,7,2] [] Required := by
  refine collision 1 4 5 7 18 ?_
  decide +kernel

theorem step341067 : Forces 13 101 13 [3,1,0,6,11,10,8,5,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step341068 : Forces 13 101 13 [3,1,12,6,11,10,8,5,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step341069 : Forces 13 101 13 [3,1,0,6,11,10,8,5,12,0,7,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step341070 : Forces 13 101 13 [3,1,0,6,11,10,8,5,0,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step245050 : Forces 13 101 12 [3,1,0,6,11,10,8,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step341067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341068⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341069⟩, step341070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341071 : Forces 13 101 13 [3,1,0,6,0,10,8,5,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step341072 : Forces 13 101 13 [3,1,12,6,0,10,8,5,11,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step341073 : Forces 13 101 13 [3,1,0,6,12,10,8,5,11,0,7,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step341074 : Forces 13 101 13 [3,1,0,6,0,10,8,5,11,12,7,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step245051 : Forces 13 101 12 [3,1,0,6,0,10,8,5,11,0,7,2] [] Required := by
  refine splitGap ?_ step341071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341072⟩, True.intro⟩, step341073⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245052 : Forces 13 101 12 [3,1,0,6,0,10,8,5,0,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step160481 : Forces 13 101 11 [3,1,0,6,0,10,8,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step245048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245049⟩, True.intro⟩, step245050⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245051⟩, step245052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245053 : Forces 13 101 12 [3,1,0,6,0,0,8,5,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step245054 : Forces 13 101 12 [3,1,11,6,0,0,8,5,10,0,7,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step341075 : Forces 13 101 13 [3,1,0,6,11,0,8,5,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step341076 : Forces 13 101 13 [3,1,12,6,11,0,8,5,10,0,7,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step341077 : Forces 13 101 13 [3,1,0,6,11,12,8,5,10,0,7,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step341078 : Forces 13 101 13 [3,1,0,6,11,0,8,5,10,12,7,2] [] Required := by
  refine priced 28 [(1,p 0x4c831441882c518828c2),(2,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step245055 : Forces 13 101 12 [3,1,0,6,11,0,8,5,10,0,7,2] [] Required := by
  refine splitGap ?_ step341075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341076⟩, True.intro⟩, True.intro⟩, step341077⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341079 : Forces 13 101 13 [3,1,0,6,0,11,8,5,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step341080 : Forces 13 101 13 [3,1,12,6,0,11,8,5,10,0,7,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step341081 : Forces 13 101 13 [3,1,0,6,12,11,8,5,10,0,7,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step341082 : Forces 13 101 13 [3,1,0,6,0,11,8,5,10,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step245056 : Forces 13 101 12 [3,1,0,6,0,11,8,5,10,0,7,2] [] Required := by
  refine splitGap ?_ step341079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341080⟩, True.intro⟩, step341081⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341082⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245057 : Forces 13 101 12 [3,1,0,6,0,0,8,5,10,11,7,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step160482 : Forces 13 101 11 [3,1,0,6,0,0,8,5,10,0,7,2] [] Required := by
  refine splitGap ?_ step245053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245054⟩, True.intro⟩, step245055⟩, step245056⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245058 : Forces 13 101 12 [3,1,0,6,0,0,8,5,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step245059 : Forces 13 101 12 [3,1,11,6,0,0,8,5,0,10,7,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step245060 : Forces 13 101 12 [3,1,0,6,11,0,8,5,0,10,7,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step245061 : Forces 13 101 12 [3,1,0,6,0,11,8,5,0,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step245062 : Forces 13 101 12 [3,1,0,6,0,0,8,5,11,10,7,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step160483 : Forces 13 101 11 [3,1,0,6,0,0,8,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step245058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245059⟩, True.intro⟩, step245060⟩, step245061⟩, True.intro⟩, True.intro⟩, step245062⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95825 : Forces 13 101 10 [3,1,0,6,0,0,8,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step160478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160479⟩, True.intro⟩, step160480⟩, step160481⟩, True.intro⟩, True.intro⟩, step160482⟩, step160483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46699 : Forces 13 101 9 [3,1,0,6,0,0,8,5,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step95825
  decide +kernel

theorem step160484 : Forces 13 101 11 [3,1,0,6,0,0,0,5,8,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step160485 : Forces 13 101 11 [3,1,10,6,0,0,0,5,8,0,7,2] [] Required := by
  refine priced 3 [(1,p 0x314a2279a2948)] ?_
  decide +kernel

theorem step160486 : Forces 13 101 11 [3,1,0,6,10,0,0,5,8,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step245063 : Forces 13 101 12 [3,1,0,6,0,10,0,5,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step245064 : Forces 13 101 12 [3,1,11,6,0,10,0,5,8,0,7,2] [] Required := by
  refine priced 10001 [(345,p 0xc98a48c52099273111ca40c51862883142),(689,p 0x192d4914a41320e61a3148),(690,p 0xc94a49320e61a3148)] ?_
  decide +kernel

theorem step245065 : Forces 13 101 12 [3,1,0,6,11,10,0,5,8,0,7,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step341083 : Forces 13 101 13 [3,1,0,6,0,10,11,5,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step341084 : Forces 13 101 13 [3,1,12,6,0,10,11,5,8,0,7,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step341085 : Forces 13 101 13 [3,1,0,6,12,10,11,5,8,0,7,2] [] Required := by
  refine priced 20 [(1,p 0xc98a48c520528e34618828c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step341086 : Forces 13 101 13 [3,1,0,6,0,10,11,5,8,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step245066 : Forces 13 101 12 [3,1,0,6,0,10,11,5,8,0,7,2] [] Required := by
  refine splitGap ?_ step341083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341084⟩, True.intro⟩, step341085⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245067 : Forces 13 101 12 [3,1,0,6,0,10,0,5,8,11,7,2] [] Required := by
  refine priced 17 [(1,p 0x1524e62239482c518828c2),(1,p 0x1324e61e31482c518820c2)] ?_
  decide +kernel

theorem step160487 : Forces 13 101 11 [3,1,0,6,0,10,0,5,8,0,7,2] [] Required := by
  refine splitGap ?_ step245063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245064⟩, True.intro⟩, step245065⟩, True.intro⟩, step245066⟩, True.intro⟩, True.intro⟩, step245067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245068 : Forces 13 101 12 [3,1,0,6,0,0,10,5,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step245069 : Forces 13 101 12 [3,1,11,6,0,0,10,5,8,0,7,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step245070 : Forces 13 101 12 [3,1,0,6,11,0,10,5,8,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step341087 : Forces 13 101 13 [3,1,0,6,0,11,10,5,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step341088 : Forces 13 101 13 [3,1,12,6,0,11,10,5,8,0,7,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step341089 : Forces 13 101 13 [3,1,0,6,12,11,10,5,8,0,7,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step341090 : Forces 13 101 13 [3,1,0,6,0,11,10,5,8,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step245071 : Forces 13 101 12 [3,1,0,6,0,11,10,5,8,0,7,2] [] Required := by
  refine splitGap ?_ step341087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341088⟩, True.intro⟩, step341089⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245072 : Forces 13 101 12 [3,1,0,6,0,0,10,5,8,11,7,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step160488 : Forces 13 101 11 [3,1,0,6,0,0,10,5,8,0,7,2] [] Required := by
  refine splitGap ?_ step245068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245069⟩, True.intro⟩, step245070⟩, step245071⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245072⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160489 : Forces 13 101 11 [3,1,0,6,0,0,0,5,8,10,7,2] [] Required := by
  refine priced 10002 [(471,p 0x2e9a2414834518828c2),(117,p 0x2689e39482c518820c2),(118,p 0x2689e39482c418820c2),(118,p 0x2689e314824418820c2),(117,p 0x2289e314824418820c2),(353,p 0x2289a314824418820c2)] ?_
  decide +kernel

theorem step95826 : Forces 13 101 10 [3,1,0,6,0,0,0,5,8,0,7,2] [] Required := by
  refine splitGap ?_ step160484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160485⟩, True.intro⟩, step160486⟩, step160487⟩, step160488⟩, True.intro⟩, True.intro⟩, step160489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46700 : Forces 13 101 9 [3,1,0,6,0,0,0,5,8,0,7,2] [] Required := by
  refine advance 10 12 ?_ step95826
  decide +kernel

theorem step160490 : Forces 13 101 11 [3,1,0,6,0,0,0,5,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step160491 : Forces 13 101 11 [3,1,10,6,0,0,0,5,0,8,7,2] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step245073 : Forces 13 101 12 [3,1,0,6,10,0,0,5,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step245074 : Forces 13 101 12 [3,1,11,6,10,0,0,5,0,8,7,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step341091 : Forces 13 101 13 [3,1,0,6,10,11,0,5,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step341092 : Forces 13 101 13 [3,1,12,6,10,11,0,5,0,8,7,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step341093 : Forces 13 101 13 [3,1,0,6,10,11,12,5,0,8,7,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step341094 : Forces 13 101 13 [3,1,0,6,10,11,0,5,12,8,7,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step245075 : Forces 13 101 12 [3,1,0,6,10,11,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step341091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341092⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341093⟩, True.intro⟩, step341094⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245076 : Forces 13 101 12 [3,1,0,6,10,0,11,5,0,8,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step245077 : Forces 13 101 12 [3,1,0,6,10,0,0,5,11,8,7,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step160492 : Forces 13 101 11 [3,1,0,6,10,0,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step245073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245074⟩, True.intro⟩, True.intro⟩, step245075⟩, step245076⟩, True.intro⟩, step245077⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245078 : Forces 13 101 12 [3,1,0,6,0,10,0,5,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step245079 : Forces 13 101 12 [3,1,11,6,0,10,0,5,0,8,7,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step245080 : Forces 13 101 12 [3,1,0,6,11,10,0,5,0,8,7,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step341095 : Forces 13 101 13 [3,1,0,6,0,10,11,5,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step341096 : Forces 13 101 13 [3,1,12,6,0,10,11,5,0,8,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step399800 : Forces 13 101 14 [3,1,0,6,12,10,11,5,0,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step399801 : Forces 13 101 14 [3,1,13,6,12,10,11,5,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step399802 : Forces 13 101 14 [3,1,0,6,12,10,11,5,13,8,7,2] [] Required := by
  refine collision 3 6 8 11 28 ?_
  decide +kernel

theorem step341097 : Forces 13 101 13 [3,1,0,6,12,10,11,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step399800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399801⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399802⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341098 : Forces 13 101 13 [3,1,0,6,0,10,11,5,12,8,7,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step245081 : Forces 13 101 12 [3,1,0,6,0,10,11,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step341095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341096⟩, True.intro⟩, step341097⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341098⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245082 : Forces 13 101 12 [3,1,0,6,0,10,0,5,11,8,7,2] [] Required := by
  refine priced 17 [(1,p 0x1524e62239482c518828c2),(1,p 0x1324e61e31482c518820c2)] ?_
  decide +kernel

theorem step160493 : Forces 13 101 11 [3,1,0,6,0,10,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step245078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245079⟩, True.intro⟩, step245080⟩, True.intro⟩, step245081⟩, True.intro⟩, step245082⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160494 : Forces 13 101 11 [3,1,0,6,0,0,10,5,0,8,7,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step160495 : Forces 13 101 11 [3,1,0,6,0,0,0,5,10,8,7,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step95827 : Forces 13 101 10 [3,1,0,6,0,0,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step160490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160491⟩, True.intro⟩, step160492⟩, step160493⟩, step160494⟩, True.intro⟩, step160495⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46701 : Forces 13 101 9 [3,1,0,6,0,0,0,5,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step95827
  decide +kernel

theorem step20410 : Forces 13 101 8 [3,1,0,6,0,0,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step46695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46696⟩, True.intro⟩, step46697⟩, step46698⟩, step46699⟩, True.intro⟩, step46700⟩, step46701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20411 : Forces 13 101 8 [3,1,0,0,6,0,0,5,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19659312826990628f2c518828c2),(1,p 0x1965925282688e628d24418820c2),(1,p 0x1965325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step20412 : Forces 13 101 8 [3,1,7,0,6,0,0,5,0,0,0,2] [] Required := by
  refine priced 9999 [(123,p 0xcb2c9694154c831468a41852082902),(494,p 0xcb2c96941344831468a41852082902),(494,p 0xcb2c94941344831468a41852082902),(617,p 0x195494a489a318a),(124,p 0x195494a479a318a),(617,p 0x65525291e318c)] ?_
  decide +kernel

theorem step20413 : Forces 13 101 8 [3,1,0,7,6,0,0,5,0,0,0,2] [] Required := by
  refine priced 20 [(1,p 0xcb2c9894154c8314418834618828c2),(1,p 0xcb2c98941344831439882c518828c2),(1,p 0x64a52839ce)] ?_
  decide +kernel

theorem step46702 : Forces 13 101 9 [3,1,0,0,6,7,0,5,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e610728f2c518828c2),(1,p 0xcb2c92941320e60e728d24418820c2),(1,p 0x6594c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step46703 : Forces 13 101 9 [3,1,8,0,6,7,0,5,0,0,0,2] [] Required := by
  refine priced 9999 [(312,p 0x65964c4a0a92730939478c41862083102),(157,p 0x65964b4a0992730839468c41862082902),(468,p 0x6595ca4a0990730839468a41852082902),(2032,p 0x195494a439ce)] ?_
  decide +kernel

theorem step46704 : Forces 13 101 9 [3,1,0,8,6,7,0,5,0,0,0,2] [] Required := by
  refine priced 9997 [(833,p 0x65964c4a0a92730839441c834618830c2),(834,p 0x195494a439ce),(833,p 0x2e5294)] ?_
  decide +kernel

theorem step46705 : Forces 13 101 9 [3,1,0,0,6,7,8,5,0,0,0,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step46706 : Forces 13 101 9 [3,1,0,0,6,7,0,5,8,0,0,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step95828 : Forces 13 101 10 [3,1,0,0,6,7,0,5,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step95829 : Forces 13 101 10 [3,1,9,0,6,7,0,5,0,8,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step95830 : Forces 13 101 10 [3,1,0,9,6,7,0,5,0,8,0,2] [] Required := by
  refine priced 9997 [(476,p 0x3262d464c4a0a92730839441c834618830c2),(476,p 0x3262d464c4a0992730839439c82c518828c2),(477,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step95831 : Forces 13 101 10 [3,1,0,0,6,7,9,5,0,8,0,2] [] Required := by
  refine priced 10000 [(179,p 0x3262d464c4a0524e29261292913c718830c2),(178,p 0x3262d464c4a0524e292612929134618830c2),(1072,p 0x64c5a8a92940d1c318818c2),(714,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step95832 : Forces 13 101 10 [3,1,0,0,6,7,0,5,9,8,0,2] [] Required := by
  refine priced 9999 [(370,p 0x3262d4316918b41524e610728d34618828c2),(741,p 0x3262d4316918b41524e610728d2c518820c2)] ?_
  decide +kernel

theorem step160496 : Forces 13 101 11 [3,1,0,0,6,7,0,5,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step160497 : Forces 13 101 11 [3,1,10,0,6,7,0,5,0,8,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step160498 : Forces 13 101 11 [3,1,0,10,6,7,0,5,0,8,9,2] [] Required := by
  refine priced 33 [(2,p 0x64c4a0a92730839441c834618830c2),(1,p 0x64c4a0a92730839441c82c518828c2)] ?_
  decide +kernel

theorem step160499 : Forces 13 101 11 [3,1,0,0,6,7,10,5,0,8,9,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step160500 : Forces 13 101 11 [3,1,0,0,6,7,0,5,10,8,9,2] [] Required := by
  refine priced 8 [(1,p 0x1324e610728d2c518820c2)] ?_
  decide +kernel

theorem step95833 : Forces 13 101 10 [3,1,0,0,6,7,0,5,0,8,9,2] [] Required := by
  refine splitGap ?_ step160496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160497⟩, step160498⟩, True.intro⟩, True.intro⟩, step160499⟩, True.intro⟩, step160500⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46707 : Forces 13 101 9 [3,1,0,0,6,7,0,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step95828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95829⟩, step95830⟩, True.intro⟩, True.intro⟩, step95831⟩, True.intro⟩, step95832⟩, True.intro⟩, step95833⟩, True.intro⟩
  decide +kernel

theorem step95834 : Forces 13 101 10 [3,1,0,0,6,7,0,5,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step95835 : Forces 13 101 10 [3,1,9,0,6,7,0,5,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step95836 : Forces 13 101 10 [3,1,0,9,6,7,0,5,0,0,8,2] [] Required := by
  refine priced 9997 [(476,p 0x1964c4a0a92730839441c834618830c2),(476,p 0x1964c4a0992730839439c82c518828c2),(477,p 0xa52839ce)] ?_
  decide +kernel

theorem step95837 : Forces 13 101 10 [3,1,0,0,6,7,9,5,0,0,8,2] [] Required := by
  refine priced 10002 [(244,p 0x1964c4a0624e312614929344818838c2),(244,p 0x1964c4a0524e25261292912c518828c2),(1219,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step245083 : Forces 13 101 12 [3,1,0,0,6,7,0,5,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step245084 : Forces 13 101 12 [3,1,11,0,6,7,0,5,9,0,8,2] [] Required := by
  refine priced 9998 [(714,p 0xc98a48c520a92730939478c41862083102),(715,p 0x16a50739c2108),(1428,p 0xa52839ce)] ?_
  decide +kernel

theorem step245085 : Forces 13 101 12 [3,1,0,11,6,7,0,5,9,0,8,2] [] Required := by
  refine priced 23 [(1,p 0xc98a48c520a94730939441c834618830c2),(1,p 0xc98a48c520a92730839439c834618828c2)] ?_
  decide +kernel

theorem step245086 : Forces 13 101 12 [3,1,0,0,6,7,11,5,9,0,8,2] [] Required := by
  refine priced 9998 [(238,p 0x326292314814a38f34618828c2),(714,p 0x326292314814a38f2c518828c2),(477,p 0x294a0e18c4)] ?_
  decide +kernel

theorem step341099 : Forces 13 101 13 [3,1,0,0,6,7,0,5,9,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step341100 : Forces 13 101 13 [3,1,12,0,6,7,0,5,9,11,8,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step341101 : Forces 13 101 13 [3,1,0,12,6,7,0,5,9,11,8,2] [] Required := by
  refine collision 3 6 7 10 25 ?_
  decide +kernel

theorem step341102 : Forces 13 101 13 [3,1,0,0,6,7,12,5,9,11,8,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step245087 : Forces 13 101 12 [3,1,0,0,6,7,0,5,9,11,8,2] [] Required := by
  refine splitGap ?_ step341099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341100⟩, step341101⟩, True.intro⟩, True.intro⟩, step341102⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160501 : Forces 13 101 11 [3,1,0,0,6,7,0,5,9,0,8,2] [] Required := by
  refine splitGap ?_ step245083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245084⟩, step245085⟩, True.intro⟩, True.intro⟩, step245086⟩, True.intro⟩, True.intro⟩, step245087⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95838 : Forces 13 101 10 [3,1,0,0,6,7,0,5,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step160501
  decide +kernel

theorem step245088 : Forces 13 101 12 [3,1,0,0,6,7,0,5,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step430499 : Forces 13 101 15 [3,1,11,0,6,7,0,5,0,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step430500 : Forces 13 101 15 [3,1,11,14,6,7,0,5,0,9,8,2] [] Required := by
  refine priced 9 [(1,p 0x64c4a0990730839439c8),(1,p 0x39ce)] ?_
  decide +kernel

theorem step430501 : Forces 13 101 15 [3,1,11,0,6,7,14,5,0,9,8,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step430502 : Forces 13 101 15 [3,1,11,0,6,7,0,5,14,9,8,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step399803 : Forces 13 101 14 [3,1,11,0,6,7,0,5,0,9,8,2] [] Required := by
  refine splitGap ?_ step430499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step430500⟩, True.intro⟩, True.intro⟩, step430501⟩, True.intro⟩, step430502⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341103 : Forces 13 101 13 [3,1,11,0,6,7,0,5,0,9,8,2] [] Required := by
  refine advance 4 6 ?_ step399803
  decide +kernel

theorem step245089 : Forces 13 101 12 [3,1,11,0,6,7,0,5,0,9,8,2] [] Required := by
  refine advance 1 3 ?_ step341103
  decide +kernel

theorem step245090 : Forces 13 101 12 [3,1,0,11,6,7,0,5,0,9,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step341104 : Forces 13 101 13 [3,1,0,0,6,7,11,5,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step341105 : Forces 13 101 13 [3,1,12,0,6,7,11,5,0,9,8,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step341106 : Forces 13 101 13 [3,1,0,12,6,7,11,5,0,9,8,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step341107 : Forces 13 101 13 [3,1,0,0,6,7,11,5,12,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step245091 : Forces 13 101 12 [3,1,0,0,6,7,11,5,0,9,8,2] [] Required := by
  refine splitGap ?_ step341104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341105⟩, step341106⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341107⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341108 : Forces 13 101 13 [3,1,0,0,6,7,0,5,11,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step341109 : Forces 13 101 13 [3,1,12,0,6,7,0,5,11,9,8,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step341110 : Forces 13 101 13 [3,1,0,12,6,7,0,5,11,9,8,2] [] Required := by
  refine collision 3 6 7 10 25 ?_
  decide +kernel

theorem step341111 : Forces 13 101 13 [3,1,0,0,6,7,12,5,11,9,8,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step245092 : Forces 13 101 12 [3,1,0,0,6,7,0,5,11,9,8,2] [] Required := by
  refine splitGap ?_ step341108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341109⟩, step341110⟩, True.intro⟩, True.intro⟩, step341111⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160502 : Forces 13 101 11 [3,1,0,0,6,7,0,5,0,9,8,2] [] Required := by
  refine splitGap ?_ step245088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245089⟩, step245090⟩, True.intro⟩, True.intro⟩, step245091⟩, True.intro⟩, step245092⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95839 : Forces 13 101 10 [3,1,0,0,6,7,0,5,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step160502
  decide +kernel

theorem step46708 : Forces 13 101 9 [3,1,0,0,6,7,0,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step95834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95835⟩, step95836⟩, True.intro⟩, True.intro⟩, step95837⟩, True.intro⟩, step95838⟩, step95839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20414 : Forces 13 101 8 [3,1,0,0,6,7,0,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step46702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46703⟩, step46704⟩, True.intro⟩, True.intro⟩, step46705⟩, True.intro⟩, step46706⟩, step46707⟩, step46708⟩, True.intro⟩
  decide +kernel

end Pure13L101
