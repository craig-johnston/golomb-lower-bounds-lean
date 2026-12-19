import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step46723 : Forces 13 101 9 [3,1,0,0,6,0,0,5,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step46724 : Forces 13 101 9 [3,1,8,0,6,0,0,5,0,0,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step160528 : Forces 13 101 11 [3,1,0,8,6,0,0,5,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step160529 : Forces 13 101 11 [3,1,10,8,6,0,0,5,0,0,7,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step160530 : Forces 13 101 11 [3,1,0,8,6,10,0,5,0,0,7,2] [] Required := by
  refine priced 33 [(2,p 0x1964c4a0a92730839441c834618830c2),(1,p 0x1964c4a0a92730839441c82c518828c2)] ?_
  decide +kernel

theorem step245119 : Forces 13 101 12 [3,1,0,8,6,0,10,5,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step245120 : Forces 13 101 12 [3,1,11,8,6,0,10,5,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step245121 : Forces 13 101 12 [3,1,0,8,6,11,10,5,0,0,7,2] [] Required := by
  refine priced 11 [(1,p 0x32c98940a49c4a4c34618828c2)] ?_
  decide +kernel

theorem step245122 : Forces 13 101 12 [3,1,0,8,6,0,10,5,11,0,7,2] [] Required := by
  refine priced 10000 [(135,p 0xc98a48c520528e4c9314418834618828c2),(676,p 0xc98a48c520528e4c831439882c518828c2),(270,p 0x64c524529044831439882c518828c2)] ?_
  decide +kernel

theorem step341119 : Forces 13 101 13 [3,1,0,8,6,0,10,5,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step341120 : Forces 13 101 13 [3,1,12,8,6,0,10,5,0,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step341121 : Forces 13 101 13 [3,1,0,8,6,12,10,5,0,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step341122 : Forces 13 101 13 [3,1,0,8,6,0,10,5,12,11,7,2] [] Required := by
  refine priced 28 [(1,p 0x4c831441882c518828c2),(2,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step245123 : Forces 13 101 12 [3,1,0,8,6,0,10,5,0,11,7,2] [] Required := by
  refine splitGap ?_ step341119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341120⟩, True.intro⟩, True.intro⟩, step341121⟩, True.intro⟩, True.intro⟩, step341122⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160531 : Forces 13 101 11 [3,1,0,8,6,0,10,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step245119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245120⟩, True.intro⟩, True.intro⟩, step245121⟩, True.intro⟩, True.intro⟩, step245122⟩, step245123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160532 : Forces 13 101 11 [3,1,0,8,6,0,0,5,10,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step245124 : Forces 13 101 12 [3,1,0,8,6,0,0,5,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step245125 : Forces 13 101 12 [3,1,11,8,6,0,0,5,0,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step245126 : Forces 13 101 12 [3,1,0,8,6,11,0,5,0,10,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step341123 : Forces 13 101 13 [3,1,0,8,6,0,11,5,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step341124 : Forces 13 101 13 [3,1,12,8,6,0,11,5,0,10,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step399813 : Forces 13 101 14 [3,1,0,8,6,12,11,5,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step399814 : Forces 13 101 14 [3,1,13,8,6,12,11,5,0,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step399815 : Forces 13 101 14 [3,1,0,8,6,12,11,5,13,10,7,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step341125 : Forces 13 101 13 [3,1,0,8,6,12,11,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step399813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399814⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399815⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341126 : Forces 13 101 13 [3,1,0,8,6,0,11,5,12,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step245127 : Forces 13 101 12 [3,1,0,8,6,0,11,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step341123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341124⟩, True.intro⟩, True.intro⟩, step341125⟩, True.intro⟩, True.intro⟩, step341126⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245128 : Forces 13 101 12 [3,1,0,8,6,0,0,5,11,10,7,2] [] Required := by
  refine priced 10001 [(769,p 0x154c831439882c518828c2),(385,p 0x1344731431882c518820c2)] ?_
  decide +kernel

theorem step160533 : Forces 13 101 11 [3,1,0,8,6,0,0,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step245124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245125⟩, True.intro⟩, True.intro⟩, step245126⟩, step245127⟩, True.intro⟩, step245128⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95871 : Forces 13 101 10 [3,1,0,8,6,0,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step160528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160529⟩, True.intro⟩, True.intro⟩, step160530⟩, step160531⟩, True.intro⟩, step160532⟩, step160533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46725 : Forces 13 101 9 [3,1,0,8,6,0,0,5,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step95871
  decide +kernel

theorem step160534 : Forces 13 101 11 [3,1,0,0,6,8,0,5,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step160535 : Forces 13 101 11 [3,1,10,0,6,8,0,5,0,0,7,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step160536 : Forces 13 101 11 [3,1,0,10,6,8,0,5,0,0,7,2] [] Required := by
  refine priced 12 [(1,p 0x1964c4a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step245129 : Forces 13 101 12 [3,1,0,0,6,8,10,5,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step245130 : Forces 13 101 12 [3,1,11,0,6,8,10,5,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step245131 : Forces 13 101 12 [3,1,0,11,6,8,10,5,0,0,7,2] [] Required := by
  refine priced 12 [(1,p 0x65931281493894984a4a34618830c2)] ?_
  decide +kernel

theorem step341127 : Forces 13 101 13 [3,1,0,0,6,8,10,5,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step341128 : Forces 13 101 13 [3,1,12,0,6,8,10,5,11,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step341129 : Forces 13 101 13 [3,1,0,12,6,8,10,5,11,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step341130 : Forces 13 101 13 [3,1,0,0,6,8,10,5,11,12,7,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step245132 : Forces 13 101 12 [3,1,0,0,6,8,10,5,11,0,7,2] [] Required := by
  refine splitGap ?_ step341127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341128⟩, step341129⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245133 : Forces 13 101 12 [3,1,0,0,6,8,10,5,0,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step160537 : Forces 13 101 11 [3,1,0,0,6,8,10,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step245129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245130⟩, step245131⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245132⟩, step245133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245134 : Forces 13 101 12 [3,1,0,0,6,8,0,5,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step245135 : Forces 13 101 12 [3,1,11,0,6,8,0,5,10,0,7,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step245136 : Forces 13 101 12 [3,1,0,11,6,8,0,5,10,0,7,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step341131 : Forces 13 101 13 [3,1,0,0,6,8,11,5,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step341132 : Forces 13 101 13 [3,1,12,0,6,8,11,5,10,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step341133 : Forces 13 101 13 [3,1,0,12,6,8,11,5,10,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step341134 : Forces 13 101 13 [3,1,0,0,6,8,11,5,10,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step245137 : Forces 13 101 12 [3,1,0,0,6,8,11,5,10,0,7,2] [] Required := by
  refine splitGap ?_ step341131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341132⟩, step341133⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341134⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341135 : Forces 13 101 13 [3,1,0,0,6,8,0,5,10,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step341136 : Forces 13 101 13 [3,1,12,0,6,8,0,5,10,11,7,2] [] Required := by
  refine priced 1 [(1,p 0x739c2108)] ?_
  decide +kernel

theorem step341137 : Forces 13 101 13 [3,1,0,12,6,8,0,5,10,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step341138 : Forces 13 101 13 [3,1,0,0,6,8,12,5,10,11,7,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step245138 : Forces 13 101 12 [3,1,0,0,6,8,0,5,10,11,7,2] [] Required := by
  refine splitGap ?_ step341135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341136⟩, step341137⟩, True.intro⟩, True.intro⟩, step341138⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160538 : Forces 13 101 11 [3,1,0,0,6,8,0,5,10,0,7,2] [] Required := by
  refine splitGap ?_ step245134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245135⟩, step245136⟩, True.intro⟩, True.intro⟩, step245137⟩, True.intro⟩, True.intro⟩, step245138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245139 : Forces 13 101 12 [3,1,0,0,6,8,0,5,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step399816 : Forces 13 101 14 [3,1,11,0,6,8,0,5,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step399817 : Forces 13 101 14 [3,1,11,13,6,8,0,5,0,10,7,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step399818 : Forces 13 101 14 [3,1,11,0,6,8,13,5,0,10,7,2] [] Required := by
  refine priced 2 [(1,p 0x4c94a02108),(1,p 0x2108)] ?_
  decide +kernel

theorem step399819 : Forces 13 101 14 [3,1,11,0,6,8,0,5,13,10,7,2] [] Required := by
  refine priced 10000 [(3333,p 0x839c2908),(3334,p 0x739c2108)] ?_
  decide +kernel

theorem step341139 : Forces 13 101 13 [3,1,11,0,6,8,0,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step399816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step399817⟩, True.intro⟩, True.intro⟩, step399818⟩, True.intro⟩, step399819⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245140 : Forces 13 101 12 [3,1,11,0,6,8,0,5,0,10,7,2] [] Required := by
  refine advance 1 3 ?_ step341139
  decide +kernel

theorem step245141 : Forces 13 101 12 [3,1,0,11,6,8,0,5,0,10,7,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step245142 : Forces 13 101 12 [3,1,0,0,6,8,11,5,0,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step341140 : Forces 13 101 13 [3,1,0,0,6,8,0,5,11,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step341141 : Forces 13 101 13 [3,1,12,0,6,8,0,5,11,10,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step341142 : Forces 13 101 13 [3,1,0,12,6,8,0,5,11,10,7,2] [] Required := by
  refine collision 3 6 7 10 26 ?_
  decide +kernel

theorem step341143 : Forces 13 101 13 [3,1,0,0,6,8,12,5,11,10,7,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step245143 : Forces 13 101 12 [3,1,0,0,6,8,0,5,11,10,7,2] [] Required := by
  refine splitGap ?_ step341140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341141⟩, step341142⟩, True.intro⟩, True.intro⟩, step341143⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160539 : Forces 13 101 11 [3,1,0,0,6,8,0,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step245139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245140⟩, step245141⟩, True.intro⟩, True.intro⟩, step245142⟩, True.intro⟩, step245143⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95872 : Forces 13 101 10 [3,1,0,0,6,8,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step160534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160535⟩, step160536⟩, True.intro⟩, True.intro⟩, step160537⟩, True.intro⟩, step160538⟩, step160539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46726 : Forces 13 101 9 [3,1,0,0,6,8,0,5,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step95872
  decide +kernel

theorem step160540 : Forces 13 101 11 [3,1,0,0,6,0,8,5,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step160541 : Forces 13 101 11 [3,1,10,0,6,0,8,5,0,0,7,2] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step245144 : Forces 13 101 12 [3,1,0,10,6,0,8,5,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step245145 : Forces 13 101 12 [3,1,11,10,6,0,8,5,0,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xcb24a50252722398a),(1,p 0xcaa4a50252722398a)] ?_
  decide +kernel

theorem step341144 : Forces 13 101 13 [3,1,0,10,6,11,8,5,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step341145 : Forces 13 101 13 [3,1,12,10,6,11,8,5,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step341146 : Forces 13 101 13 [3,1,0,10,6,11,8,5,12,0,7,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step341147 : Forces 13 101 13 [3,1,0,10,6,11,8,5,0,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step245146 : Forces 13 101 12 [3,1,0,10,6,11,8,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step341144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341145⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341146⟩, step341147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245147 : Forces 13 101 12 [3,1,0,10,6,0,8,5,11,0,7,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step341148 : Forces 13 101 13 [3,1,0,10,6,0,8,5,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step341149 : Forces 13 101 13 [3,1,12,10,6,0,8,5,0,11,7,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step341150 : Forces 13 101 13 [3,1,0,10,6,12,8,5,0,11,7,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step341151 : Forces 13 101 13 [3,1,0,10,6,0,8,5,12,11,7,2] [] Required := by
  refine priced 28 [(1,p 0x4c831441882c518828c2),(2,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step245148 : Forces 13 101 12 [3,1,0,10,6,0,8,5,0,11,7,2] [] Required := by
  refine splitGap ?_ step341148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341149⟩, True.intro⟩, True.intro⟩, step341150⟩, True.intro⟩, True.intro⟩, step341151⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160542 : Forces 13 101 11 [3,1,0,10,6,0,8,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step245144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245145⟩, True.intro⟩, True.intro⟩, step245146⟩, True.intro⟩, True.intro⟩, step245147⟩, step245148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245149 : Forces 13 101 12 [3,1,0,0,6,10,8,5,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step245150 : Forces 13 101 12 [3,1,11,0,6,10,8,5,0,0,7,2] [] Required := by
  refine priced 20 [(1,p 0x32a92940949c68a41852082102),(4,p 0x194c94a02908),(4,p 0x154c94a02108)] ?_
  decide +kernel

theorem step341152 : Forces 13 101 13 [3,1,0,11,6,10,8,5,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step341153 : Forces 13 101 13 [3,1,12,11,6,10,8,5,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step341154 : Forces 13 101 13 [3,1,0,11,6,10,8,5,12,0,7,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step430507 : Forces 13 101 15 [3,1,0,11,6,10,8,5,0,12,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430508 : Forces 13 101 15 [3,1,14,11,6,10,8,5,0,12,7,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step430509 : Forces 13 101 15 [3,1,0,11,6,10,8,5,14,12,7,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step399820 : Forces 13 101 14 [3,1,0,11,6,10,8,5,0,12,7,2] [] Required := by
  refine splitGap ?_ step430507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430508⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430509⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341155 : Forces 13 101 13 [3,1,0,11,6,10,8,5,0,12,7,2] [] Required := by
  refine advance 6 8 ?_ step399820
  decide +kernel

theorem step245151 : Forces 13 101 12 [3,1,0,11,6,10,8,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step341152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341153⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341154⟩, step341155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245152 : Forces 13 101 12 [3,1,0,0,6,10,8,5,11,0,7,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step245153 : Forces 13 101 12 [3,1,0,0,6,10,8,5,0,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step160543 : Forces 13 101 11 [3,1,0,0,6,10,8,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step245149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245150⟩, step245151⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245152⟩, step245153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245154 : Forces 13 101 12 [3,1,0,0,6,0,8,5,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step245155 : Forces 13 101 12 [3,1,11,0,6,0,8,5,10,0,7,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step245156 : Forces 13 101 12 [3,1,0,11,6,0,8,5,10,0,7,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520528e4c9314418834618828c2),(4,p 0xc98a48c520528e4c831439882c518828c2),(1,p 0x318c1c318818c2)] ?_
  decide +kernel

theorem step245157 : Forces 13 101 12 [3,1,0,0,6,11,8,5,10,0,7,2] [] Required := by
  refine priced 9999 [(952,p 0x326292314814a38f2c518828c2),(477,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step245158 : Forces 13 101 12 [3,1,0,0,6,0,8,5,10,11,7,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step160544 : Forces 13 101 11 [3,1,0,0,6,0,8,5,10,0,7,2] [] Required := by
  refine splitGap ?_ step245154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245155⟩, step245156⟩, True.intro⟩, step245157⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245159 : Forces 13 101 12 [3,1,0,0,6,0,8,5,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step245160 : Forces 13 101 12 [3,1,11,0,6,0,8,5,0,10,7,2] [] Required := by
  refine priced 1 [(1,p 0x1294863182108)] ?_
  decide +kernel

theorem step245161 : Forces 13 101 12 [3,1,0,11,6,0,8,5,0,10,7,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step245162 : Forces 13 101 12 [3,1,0,0,6,11,8,5,0,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step245163 : Forces 13 101 12 [3,1,0,0,6,0,8,5,11,10,7,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step160545 : Forces 13 101 11 [3,1,0,0,6,0,8,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step245159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245160⟩, step245161⟩, True.intro⟩, step245162⟩, True.intro⟩, True.intro⟩, step245163⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95873 : Forces 13 101 10 [3,1,0,0,6,0,8,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step160540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160541⟩, step160542⟩, True.intro⟩, step160543⟩, True.intro⟩, True.intro⟩, step160544⟩, step160545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46727 : Forces 13 101 9 [3,1,0,0,6,0,8,5,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step95873
  decide +kernel

theorem step160546 : Forces 13 101 11 [3,1,0,0,6,0,0,5,8,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step160547 : Forces 13 101 11 [3,1,10,0,6,0,0,5,8,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a41344831468a41852082902),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step160548 : Forces 13 101 11 [3,1,0,10,6,0,0,5,8,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step245164 : Forces 13 101 12 [3,1,0,0,6,10,0,5,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step245165 : Forces 13 101 12 [3,1,11,0,6,10,0,5,8,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step245166 : Forces 13 101 12 [3,1,0,11,6,10,0,5,8,0,7,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step245167 : Forces 13 101 12 [3,1,0,0,6,10,11,5,8,0,7,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step245168 : Forces 13 101 12 [3,1,0,0,6,10,0,5,8,11,7,2] [] Required := by
  refine priced 17 [(1,p 0x1524e610728d2c518828c2),(1,p 0x1324e610728d2c518820c2)] ?_
  decide +kernel

theorem step160549 : Forces 13 101 11 [3,1,0,0,6,10,0,5,8,0,7,2] [] Required := by
  refine splitGap ?_ step245164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245165⟩, step245166⟩, True.intro⟩, True.intro⟩, step245167⟩, True.intro⟩, True.intro⟩, step245168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160550 : Forces 13 101 11 [3,1,0,0,6,0,10,5,8,0,7,2] [] Required := by
  refine priced 10001 [(143,p 0x19314918a40a51c992629134618830c2),(857,p 0x19314918a40a51c992628d2c518828c2),(286,p 0x631848e18c4)] ?_
  decide +kernel

theorem step160551 : Forces 13 101 11 [3,1,0,0,6,0,0,5,8,10,7,2] [] Required := by
  refine priced 9 [(1,p 0x2a990628d2c518828c2)] ?_
  decide +kernel

theorem step95874 : Forces 13 101 10 [3,1,0,0,6,0,0,5,8,0,7,2] [] Required := by
  refine splitGap ?_ step160546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160547⟩, step160548⟩, True.intro⟩, step160549⟩, step160550⟩, True.intro⟩, True.intro⟩, step160551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46728 : Forces 13 101 9 [3,1,0,0,6,0,0,5,8,0,7,2] [] Required := by
  refine advance 10 12 ?_ step95874
  decide +kernel

theorem step160552 : Forces 13 101 11 [3,1,0,0,6,0,0,5,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step160553 : Forces 13 101 11 [3,1,10,0,6,0,0,5,0,8,7,2] [] Required := by
  refine priced 2 [(1,p 0x99294113463142908)] ?_
  decide +kernel

theorem step245169 : Forces 13 101 12 [3,1,0,10,6,0,0,5,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step245170 : Forces 13 101 12 [3,1,11,10,6,0,0,5,0,8,7,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step245171 : Forces 13 101 12 [3,1,0,10,6,11,0,5,0,8,7,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step245172 : Forces 13 101 12 [3,1,0,10,6,0,11,5,0,8,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step245173 : Forces 13 101 12 [3,1,0,10,6,0,0,5,11,8,7,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step160554 : Forces 13 101 11 [3,1,0,10,6,0,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step245169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245170⟩, True.intro⟩, True.intro⟩, step245171⟩, step245172⟩, True.intro⟩, step245173⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245174 : Forces 13 101 12 [3,1,0,0,6,10,0,5,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step245175 : Forces 13 101 12 [3,1,11,0,6,10,0,5,0,8,7,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step245176 : Forces 13 101 12 [3,1,0,11,6,10,0,5,0,8,7,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step245177 : Forces 13 101 12 [3,1,0,0,6,10,11,5,0,8,7,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step245178 : Forces 13 101 12 [3,1,0,0,6,10,0,5,11,8,7,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step160555 : Forces 13 101 11 [3,1,0,0,6,10,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step245174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245175⟩, step245176⟩, True.intro⟩, True.intro⟩, step245177⟩, True.intro⟩, step245178⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160556 : Forces 13 101 11 [3,1,0,0,6,0,10,5,0,8,7,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step160557 : Forces 13 101 11 [3,1,0,0,6,0,0,5,10,8,7,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step95875 : Forces 13 101 10 [3,1,0,0,6,0,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step160552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160553⟩, step160554⟩, True.intro⟩, step160555⟩, step160556⟩, True.intro⟩, step160557⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46729 : Forces 13 101 9 [3,1,0,0,6,0,0,5,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step95875
  decide +kernel

theorem step20418 : Forces 13 101 8 [3,1,0,0,6,0,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step46723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46724⟩, step46725⟩, True.intro⟩, step46726⟩, step46727⟩, True.intro⟩, step46728⟩, step46729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20419 : Forces 13 101 8 [3,1,0,0,0,6,0,5,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1965931282649cc44f2c518828c2),(1,p 0x1965925282641cc3cd24418820c2),(1,p 0x1965325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step20420 : Forces 13 101 8 [3,1,7,0,0,6,0,5,0,0,0,2] [] Required := by
  refine priced 10001 [(435,p 0xcb2c98941524e62268c41862083102),(217,p 0xcb2a94941120e61e58841842082102),(435,p 0xcb2a94941120e61a58841842082102),(217,p 0xcb2a92941120e61a58841842082102),(435,p 0xcaa99294111ce61a2108),(1087,p 0x32a92948739c294a)] ?_
  decide +kernel

end Pure13L101
