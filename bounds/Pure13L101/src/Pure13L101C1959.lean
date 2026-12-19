import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step46765 : Forces 13 101 9 [3,1,0,0,0,6,0,5,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step46766 : Forces 13 101 9 [3,1,8,0,0,6,0,5,0,0,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step160644 : Forces 13 101 11 [3,1,0,8,0,6,0,5,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step160645 : Forces 13 101 11 [3,1,10,8,0,6,0,5,0,0,7,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step245242 : Forces 13 101 12 [3,1,0,8,10,6,0,5,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step245243 : Forces 13 101 12 [3,1,11,8,10,6,0,5,0,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step245244 : Forces 13 101 12 [3,1,0,8,10,6,11,5,0,0,7,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step245245 : Forces 13 101 12 [3,1,0,8,10,6,0,5,11,0,7,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step245246 : Forces 13 101 12 [3,1,0,8,10,6,0,5,0,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step160646 : Forces 13 101 11 [3,1,0,8,10,6,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step245242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245243⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245244⟩, True.intro⟩, step245245⟩, step245246⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245247 : Forces 13 101 12 [3,1,0,8,0,6,10,5,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step245248 : Forces 13 101 12 [3,1,11,8,0,6,10,5,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step341200 : Forces 13 101 13 [3,1,0,8,11,6,10,5,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step341201 : Forces 13 101 13 [3,1,12,8,11,6,10,5,0,0,7,2] [] Required := by
  refine collision 1 4 5 8 21 ?_
  decide +kernel

theorem step341202 : Forces 13 101 13 [3,1,0,8,11,6,10,5,12,0,7,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step341203 : Forces 13 101 13 [3,1,0,8,11,6,10,5,0,12,7,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step245249 : Forces 13 101 12 [3,1,0,8,11,6,10,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step341200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341201⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341202⟩, step341203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245250 : Forces 13 101 12 [3,1,0,8,0,6,10,5,11,0,7,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step341204 : Forces 13 101 13 [3,1,0,8,0,6,10,5,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step341205 : Forces 13 101 13 [3,1,12,8,0,6,10,5,0,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step341206 : Forces 13 101 13 [3,1,0,8,12,6,10,5,0,11,7,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step341207 : Forces 13 101 13 [3,1,0,8,0,6,10,5,12,11,7,2] [] Required := by
  refine priced 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step245251 : Forces 13 101 12 [3,1,0,8,0,6,10,5,0,11,7,2] [] Required := by
  refine splitGap ?_ step341204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341205⟩, True.intro⟩, step341206⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341207⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160647 : Forces 13 101 11 [3,1,0,8,0,6,10,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step245247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245248⟩, True.intro⟩, step245249⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245250⟩, step245251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245252 : Forces 13 101 12 [3,1,0,8,0,6,0,5,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step245253 : Forces 13 101 12 [3,1,11,8,0,6,0,5,10,0,7,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step341208 : Forces 13 101 13 [3,1,0,8,11,6,0,5,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step341209 : Forces 13 101 13 [3,1,12,8,11,6,0,5,10,0,7,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step341210 : Forces 13 101 13 [3,1,0,8,11,6,12,5,10,0,7,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step341211 : Forces 13 101 13 [3,1,0,8,11,6,0,5,10,12,7,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step245254 : Forces 13 101 12 [3,1,0,8,11,6,0,5,10,0,7,2] [] Required := by
  refine splitGap ?_ step341208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341209⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341210⟩, True.intro⟩, True.intro⟩, step341211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341212 : Forces 13 101 13 [3,1,0,8,0,6,11,5,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step341213 : Forces 13 101 13 [3,1,12,8,0,6,11,5,10,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step341214 : Forces 13 101 13 [3,1,0,8,12,6,11,5,10,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step341215 : Forces 13 101 13 [3,1,0,8,0,6,11,5,10,12,7,2] [] Required := by
  refine collision 5 8 8 10 22 ?_
  decide +kernel

theorem step245255 : Forces 13 101 12 [3,1,0,8,0,6,11,5,10,0,7,2] [] Required := by
  refine splitGap ?_ step341212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341213⟩, True.intro⟩, step341214⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341216 : Forces 13 101 13 [3,1,0,8,0,6,0,5,10,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step341217 : Forces 13 101 13 [3,1,12,8,0,6,0,5,10,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step341218 : Forces 13 101 13 [3,1,0,8,12,6,0,5,10,11,7,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step341219 : Forces 13 101 13 [3,1,0,8,0,6,12,5,10,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step245256 : Forces 13 101 12 [3,1,0,8,0,6,0,5,10,11,7,2] [] Required := by
  refine splitGap ?_ step341216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341217⟩, True.intro⟩, step341218⟩, True.intro⟩, step341219⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160648 : Forces 13 101 11 [3,1,0,8,0,6,0,5,10,0,7,2] [] Required := by
  refine splitGap ?_ step245252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245253⟩, True.intro⟩, step245254⟩, True.intro⟩, step245255⟩, True.intro⟩, True.intro⟩, step245256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245257 : Forces 13 101 12 [3,1,0,8,0,6,0,5,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step245258 : Forces 13 101 12 [3,1,11,8,0,6,0,5,0,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step245259 : Forces 13 101 12 [3,1,0,8,11,6,0,5,0,10,7,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step245260 : Forces 13 101 12 [3,1,0,8,0,6,11,5,0,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step341220 : Forces 13 101 13 [3,1,0,8,0,6,0,5,11,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step341221 : Forces 13 101 13 [3,1,12,8,0,6,0,5,11,10,7,2] [] Required := by
  refine collision 1 4 8 10 21 ?_
  decide +kernel

theorem step341222 : Forces 13 101 13 [3,1,0,8,12,6,0,5,11,10,7,2] [] Required := by
  refine collision 3 6 7 10 26 ?_
  decide +kernel

theorem step341223 : Forces 13 101 13 [3,1,0,8,0,6,12,5,11,10,7,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step245261 : Forces 13 101 12 [3,1,0,8,0,6,0,5,11,10,7,2] [] Required := by
  refine splitGap ?_ step341220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341221⟩, True.intro⟩, step341222⟩, True.intro⟩, step341223⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160649 : Forces 13 101 11 [3,1,0,8,0,6,0,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step245257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245258⟩, True.intro⟩, step245259⟩, True.intro⟩, step245260⟩, True.intro⟩, step245261⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95961 : Forces 13 101 10 [3,1,0,8,0,6,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step160644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160645⟩, True.intro⟩, step160646⟩, True.intro⟩, step160647⟩, True.intro⟩, step160648⟩, step160649⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46767 : Forces 13 101 9 [3,1,0,8,0,6,0,5,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step95961
  decide +kernel

theorem step160650 : Forces 13 101 11 [3,1,0,0,8,6,0,5,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step160651 : Forces 13 101 11 [3,1,10,0,8,6,0,5,0,0,7,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step245262 : Forces 13 101 12 [3,1,0,10,8,6,0,5,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step245263 : Forces 13 101 12 [3,1,11,10,8,6,0,5,0,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step245264 : Forces 13 101 12 [3,1,0,10,8,6,11,5,0,0,7,2] [] Required := by
  refine priced 12 [(1,p 0x65931281493894984a4a34618830c2)] ?_
  decide +kernel

theorem step245265 : Forces 13 101 12 [3,1,0,10,8,6,0,5,11,0,7,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step245266 : Forces 13 101 12 [3,1,0,10,8,6,0,5,0,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step160652 : Forces 13 101 11 [3,1,0,10,8,6,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step245262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245263⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245264⟩, True.intro⟩, step245265⟩, step245266⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245267 : Forces 13 101 12 [3,1,0,0,8,6,10,5,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step245268 : Forces 13 101 12 [3,1,11,0,8,6,10,5,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step341224 : Forces 13 101 13 [3,1,0,11,8,6,10,5,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step341225 : Forces 13 101 13 [3,1,12,11,8,6,10,5,0,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step341226 : Forces 13 101 13 [3,1,0,11,8,6,10,5,12,0,7,2] [] Required := by
  refine priced 33 [(1,p 0x19314918a40c51c528c3c718838c2),(2,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step341227 : Forces 13 101 13 [3,1,0,11,8,6,10,5,0,12,7,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step245269 : Forces 13 101 12 [3,1,0,11,8,6,10,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step341224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341225⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341226⟩, step341227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245270 : Forces 13 101 12 [3,1,0,0,8,6,10,5,11,0,7,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step341228 : Forces 13 101 13 [3,1,0,0,8,6,10,5,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step341229 : Forces 13 101 13 [3,1,12,0,8,6,10,5,0,11,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step341230 : Forces 13 101 13 [3,1,0,12,8,6,10,5,0,11,7,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step341231 : Forces 13 101 13 [3,1,0,0,8,6,10,5,12,11,7,2] [] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step245271 : Forces 13 101 12 [3,1,0,0,8,6,10,5,0,11,7,2] [] Required := by
  refine splitGap ?_ step341228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341229⟩, step341230⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341231⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160653 : Forces 13 101 11 [3,1,0,0,8,6,10,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step245267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245268⟩, step245269⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245270⟩, step245271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245272 : Forces 13 101 12 [3,1,0,0,8,6,0,5,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step245273 : Forces 13 101 12 [3,1,11,0,8,6,0,5,10,0,7,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step341232 : Forces 13 101 13 [3,1,0,11,8,6,0,5,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step341233 : Forces 13 101 13 [3,1,12,11,8,6,0,5,10,0,7,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730739439c8),(1,p 0x39ce)] ?_
  decide +kernel

theorem step341234 : Forces 13 101 13 [3,1,0,11,8,6,12,5,10,0,7,2] [] Required := by
  refine priced 33 [(1,p 0x19314918a40c51c528c3c718838c2),(2,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step341235 : Forces 13 101 13 [3,1,0,11,8,6,0,5,10,12,7,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step245274 : Forces 13 101 12 [3,1,0,11,8,6,0,5,10,0,7,2] [] Required := by
  refine splitGap ?_ step341232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341233⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341234⟩, True.intro⟩, True.intro⟩, step341235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341236 : Forces 13 101 13 [3,1,0,0,8,6,11,5,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step341237 : Forces 13 101 13 [3,1,12,0,8,6,11,5,10,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step341238 : Forces 13 101 13 [3,1,0,12,8,6,11,5,10,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step341239 : Forces 13 101 13 [3,1,0,0,8,6,11,5,10,12,7,2] [] Required := by
  refine collision 5 8 8 10 22 ?_
  decide +kernel

theorem step245275 : Forces 13 101 12 [3,1,0,0,8,6,11,5,10,0,7,2] [] Required := by
  refine splitGap ?_ step341236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341237⟩, step341238⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341240 : Forces 13 101 13 [3,1,0,0,8,6,0,5,10,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step341241 : Forces 13 101 13 [3,1,12,0,8,6,0,5,10,11,7,2] [] Required := by
  refine priced 1 [(1,p 0x739c2108)] ?_
  decide +kernel

theorem step341242 : Forces 13 101 13 [3,1,0,12,8,6,0,5,10,11,7,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step341243 : Forces 13 101 13 [3,1,0,0,8,6,12,5,10,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step245276 : Forces 13 101 12 [3,1,0,0,8,6,0,5,10,11,7,2] [] Required := by
  refine splitGap ?_ step341240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341241⟩, step341242⟩, True.intro⟩, True.intro⟩, step341243⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160654 : Forces 13 101 11 [3,1,0,0,8,6,0,5,10,0,7,2] [] Required := by
  refine splitGap ?_ step245272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245273⟩, step245274⟩, True.intro⟩, True.intro⟩, step245275⟩, True.intro⟩, True.intro⟩, step245276⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245277 : Forces 13 101 12 [3,1,0,0,8,6,0,5,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step399825 : Forces 13 101 14 [3,1,11,0,8,6,0,5,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step449043 : Forces 13 101 17 [3,1,11,13,8,6,0,5,0,10,7,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step449044 : Forces 13 101 17 [3,1,11,13,8,6,16,5,0,10,7,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step449045 : Forces 13 101 17 [3,1,11,13,8,6,0,5,16,10,7,2] [] Required := by
  refine collision 1 5 8 11 33 ?_
  decide +kernel

theorem step443759 : Forces 13 101 16 [3,1,11,13,8,6,0,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step449043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449044⟩, True.intro⟩, step449045⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step430526 : Forces 13 101 15 [3,1,11,13,8,6,0,5,0,10,7,2] [] Required := by
  refine advance 0 3 ?_ step443759
  decide +kernel

theorem step399826 : Forces 13 101 14 [3,1,11,13,8,6,0,5,0,10,7,2] [] Required := by
  refine advance 4 6 ?_ step430526
  decide +kernel

theorem step399827 : Forces 13 101 14 [3,1,11,0,8,6,13,5,0,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step399828 : Forces 13 101 14 [3,1,11,0,8,6,0,5,13,10,7,2] [] Required := by
  refine priced 10000 [(3333,p 0x839c2908),(3334,p 0x739c2108)] ?_
  decide +kernel

theorem step341244 : Forces 13 101 13 [3,1,11,0,8,6,0,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step399825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step399826⟩, True.intro⟩, True.intro⟩, step399827⟩, True.intro⟩, step399828⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245278 : Forces 13 101 12 [3,1,11,0,8,6,0,5,0,10,7,2] [] Required := by
  refine advance 1 3 ?_ step341244
  decide +kernel

theorem step245279 : Forces 13 101 12 [3,1,0,11,8,6,0,5,0,10,7,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step245280 : Forces 13 101 12 [3,1,0,0,8,6,11,5,0,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step341245 : Forces 13 101 13 [3,1,0,0,8,6,0,5,11,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step341246 : Forces 13 101 13 [3,1,12,0,8,6,0,5,11,10,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step341247 : Forces 13 101 13 [3,1,0,12,8,6,0,5,11,10,7,2] [] Required := by
  refine collision 3 6 7 10 26 ?_
  decide +kernel

theorem step341248 : Forces 13 101 13 [3,1,0,0,8,6,12,5,11,10,7,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step245281 : Forces 13 101 12 [3,1,0,0,8,6,0,5,11,10,7,2] [] Required := by
  refine splitGap ?_ step341245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341246⟩, step341247⟩, True.intro⟩, True.intro⟩, step341248⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160655 : Forces 13 101 11 [3,1,0,0,8,6,0,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step245277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245278⟩, step245279⟩, True.intro⟩, True.intro⟩, step245280⟩, True.intro⟩, step245281⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95962 : Forces 13 101 10 [3,1,0,0,8,6,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step160650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160651⟩, step160652⟩, True.intro⟩, True.intro⟩, step160653⟩, True.intro⟩, step160654⟩, step160655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46768 : Forces 13 101 9 [3,1,0,0,8,6,0,5,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step95962
  decide +kernel

theorem step160656 : Forces 13 101 11 [3,1,0,0,0,6,8,5,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step160657 : Forces 13 101 11 [3,1,10,0,0,6,8,5,0,0,7,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step245282 : Forces 13 101 12 [3,1,0,10,0,6,8,5,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step245283 : Forces 13 101 12 [3,1,11,10,0,6,8,5,0,0,7,2] [] Required := by
  refine priced 3 [(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step341249 : Forces 13 101 13 [3,1,0,10,11,6,8,5,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step341250 : Forces 13 101 13 [3,1,12,10,11,6,8,5,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step341251 : Forces 13 101 13 [3,1,0,10,11,6,8,5,12,0,7,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step341252 : Forces 13 101 13 [3,1,0,10,11,6,8,5,0,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step245284 : Forces 13 101 12 [3,1,0,10,11,6,8,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step341249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341250⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341251⟩, step341252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341253 : Forces 13 101 13 [3,1,0,10,0,6,8,5,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step341254 : Forces 13 101 13 [3,1,12,10,0,6,8,5,11,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step341255 : Forces 13 101 13 [3,1,0,10,12,6,8,5,11,0,7,2] [] Required := by
  refine priced 33 [(1,p 0x19314918a40c51c528c3c718838c2),(2,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step341256 : Forces 13 101 13 [3,1,0,10,0,6,8,5,11,12,7,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step245285 : Forces 13 101 12 [3,1,0,10,0,6,8,5,11,0,7,2] [] Required := by
  refine splitGap ?_ step341253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341254⟩, True.intro⟩, step341255⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341257 : Forces 13 101 13 [3,1,0,10,0,6,8,5,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step341258 : Forces 13 101 13 [3,1,12,10,0,6,8,5,0,11,7,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step341259 : Forces 13 101 13 [3,1,0,10,12,6,8,5,0,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step341260 : Forces 13 101 13 [3,1,0,10,0,6,8,5,12,11,7,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step245286 : Forces 13 101 12 [3,1,0,10,0,6,8,5,0,11,7,2] [] Required := by
  refine splitGap ?_ step341257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341258⟩, True.intro⟩, step341259⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341260⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160658 : Forces 13 101 11 [3,1,0,10,0,6,8,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step245282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245283⟩, True.intro⟩, step245284⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245285⟩, step245286⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245287 : Forces 13 101 12 [3,1,0,0,10,6,8,5,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step245288 : Forces 13 101 12 [3,1,11,0,10,6,8,5,0,0,7,2] [] Required := by
  refine priced 20 [(1,p 0x32a92940949c68a41852082102),(4,p 0x194c94a02908),(4,p 0x154c94a02108)] ?_
  decide +kernel

theorem step341261 : Forces 13 101 13 [3,1,0,11,10,6,8,5,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step341262 : Forces 13 101 13 [3,1,12,11,10,6,8,5,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step341263 : Forces 13 101 13 [3,1,0,11,10,6,8,5,12,0,7,2] [] Required := by
  refine priced 33 [(1,p 0x19314918a40c51c528c3c718838c2),(2,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step341264 : Forces 13 101 13 [3,1,0,11,10,6,8,5,0,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step245289 : Forces 13 101 12 [3,1,0,11,10,6,8,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step341261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341262⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341263⟩, step341264⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245290 : Forces 13 101 12 [3,1,0,0,10,6,8,5,11,0,7,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step245291 : Forces 13 101 12 [3,1,0,0,10,6,8,5,0,11,7,2] [] Required := by
  refine priced 10000 [(1667,p 0x15252812938b1c318818c2),(1666,p 0x992940b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step160659 : Forces 13 101 11 [3,1,0,0,10,6,8,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step245287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245288⟩, step245289⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245290⟩, step245291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160660 : Forces 13 101 11 [3,1,0,0,0,6,8,5,10,0,7,2] [] Required := by
  refine priced 9999 [(147,p 0x19314918a40c51c628c4d33c718830c2),(1029,p 0x64c524529044d24418820c2),(589,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step160661 : Forces 13 101 11 [3,1,0,0,0,6,8,5,0,10,7,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step95963 : Forces 13 101 10 [3,1,0,0,0,6,8,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step160656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160657⟩, step160658⟩, step160659⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160660⟩, step160661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46769 : Forces 13 101 9 [3,1,0,0,0,6,8,5,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step95963
  decide +kernel

theorem step160662 : Forces 13 101 11 [3,1,0,0,0,6,0,5,8,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step160663 : Forces 13 101 11 [3,1,10,0,0,6,0,5,8,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x52941ce7162108)] ?_
  decide +kernel

theorem step245292 : Forces 13 101 12 [3,1,0,10,0,6,0,5,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step430527 : Forces 13 101 15 [3,1,11,10,0,6,0,5,8,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step449046 : Forces 13 101 17 [3,1,11,10,14,6,0,5,8,0,7,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step449047 : Forces 13 101 17 [3,1,11,10,14,6,16,5,8,0,7,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step449048 : Forces 13 101 17 [3,1,11,10,14,6,0,5,8,16,7,2] [] Required := by
  refine collision 0 4 9 12 25 ?_
  decide +kernel

theorem step443760 : Forces 13 101 16 [3,1,11,10,14,6,0,5,8,0,7,2] [] Required := by
  refine splitGap ?_ step449046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449047⟩, True.intro⟩, True.intro⟩, step449048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step430528 : Forces 13 101 15 [3,1,11,10,14,6,0,5,8,0,7,2] [] Required := by
  refine advance 0 3 ?_ step443760
  decide +kernel

theorem step430529 : Forces 13 101 15 [3,1,11,10,0,6,14,5,8,0,7,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step430530 : Forces 13 101 15 [3,1,11,10,0,6,0,5,8,14,7,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step399829 : Forces 13 101 14 [3,1,11,10,0,6,0,5,8,0,7,2] [] Required := by
  refine splitGap ?_ step430527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430528⟩, True.intro⟩, step430529⟩, True.intro⟩, True.intro⟩, step430530⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341265 : Forces 13 101 13 [3,1,11,10,0,6,0,5,8,0,7,2] [] Required := by
  refine advance 7 9 ?_ step399829
  decide +kernel

theorem step245293 : Forces 13 101 12 [3,1,11,10,0,6,0,5,8,0,7,2] [] Required := by
  refine advance 1 3 ?_ step341265
  decide +kernel

theorem step341266 : Forces 13 101 13 [3,1,0,10,11,6,0,5,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step341267 : Forces 13 101 13 [3,1,12,10,11,6,0,5,8,0,7,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step341268 : Forces 13 101 13 [3,1,0,10,11,6,12,5,8,0,7,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step341269 : Forces 13 101 13 [3,1,0,10,11,6,0,5,8,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step245294 : Forces 13 101 12 [3,1,0,10,11,6,0,5,8,0,7,2] [] Required := by
  refine splitGap ?_ step341266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341267⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341268⟩, True.intro⟩, True.intro⟩, step341269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341270 : Forces 13 101 13 [3,1,0,10,0,6,11,5,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step341271 : Forces 13 101 13 [3,1,12,10,0,6,11,5,8,0,7,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step341272 : Forces 13 101 13 [3,1,0,10,12,6,11,5,8,0,7,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step341273 : Forces 13 101 13 [3,1,0,10,0,6,11,5,8,12,7,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step245295 : Forces 13 101 12 [3,1,0,10,0,6,11,5,8,0,7,2] [] Required := by
  refine splitGap ?_ step341270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341271⟩, True.intro⟩, step341272⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245296 : Forces 13 101 12 [3,1,0,10,0,6,0,5,8,11,7,2] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step160664 : Forces 13 101 11 [3,1,0,10,0,6,0,5,8,0,7,2] [] Required := by
  refine splitGap ?_ step245292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245293⟩, True.intro⟩, step245294⟩, True.intro⟩, step245295⟩, True.intro⟩, True.intro⟩, step245296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245297 : Forces 13 101 12 [3,1,0,0,10,6,0,5,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step245298 : Forces 13 101 12 [3,1,11,0,10,6,0,5,8,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step341274 : Forces 13 101 13 [3,1,0,11,10,6,0,5,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step341275 : Forces 13 101 13 [3,1,12,11,10,6,0,5,8,0,7,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step341276 : Forces 13 101 13 [3,1,0,11,10,6,12,5,8,0,7,2] [] Required := by
  refine priced 9997 [(417,p 0x19314918a40c51c528c34618830c2),(416,p 0x19314918a40a51c528c34618830c2)] ?_
  decide +kernel

theorem step341277 : Forces 13 101 13 [3,1,0,11,10,6,0,5,8,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step245299 : Forces 13 101 12 [3,1,0,11,10,6,0,5,8,0,7,2] [] Required := by
  refine splitGap ?_ step341274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341275⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341276⟩, True.intro⟩, True.intro⟩, step341277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245300 : Forces 13 101 12 [3,1,0,0,10,6,11,5,8,0,7,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step245301 : Forces 13 101 12 [3,1,0,0,10,6,0,5,8,11,7,2] [] Required := by
  refine priced 17 [(1,p 0x1524e610728d2c518828c2),(1,p 0x1324e610728d2c518820c2)] ?_
  decide +kernel

theorem step160665 : Forces 13 101 11 [3,1,0,0,10,6,0,5,8,0,7,2] [] Required := by
  refine splitGap ?_ step245297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245298⟩, step245299⟩, True.intro⟩, True.intro⟩, step245300⟩, True.intro⟩, True.intro⟩, step245301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245302 : Forces 13 101 12 [3,1,0,0,0,6,10,5,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step245303 : Forces 13 101 12 [3,1,11,0,0,6,10,5,8,0,7,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step341278 : Forces 13 101 13 [3,1,0,11,0,6,10,5,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step341279 : Forces 13 101 13 [3,1,12,11,0,6,10,5,8,0,7,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step341280 : Forces 13 101 13 [3,1,0,11,12,6,10,5,8,0,7,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step341281 : Forces 13 101 13 [3,1,0,11,0,6,10,5,8,12,7,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step245304 : Forces 13 101 12 [3,1,0,11,0,6,10,5,8,0,7,2] [] Required := by
  refine splitGap ?_ step341278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341279⟩, True.intro⟩, step341280⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245305 : Forces 13 101 12 [3,1,0,0,11,6,10,5,8,0,7,2] [] Required := by
  refine priced 9999 [(476,p 0x64c5246290314714a31134618830c2),(476,p 0x19314914a40d24418820c2),(477,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step245306 : Forces 13 101 12 [3,1,0,0,0,6,10,5,8,11,7,2] [] Required := by
  refine priced 18 [(1,p 0x44f2c518828c2),(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step160666 : Forces 13 101 11 [3,1,0,0,0,6,10,5,8,0,7,2] [] Required := by
  refine splitGap ?_ step245302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245303⟩, step245304⟩, step245305⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245306⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160667 : Forces 13 101 11 [3,1,0,0,0,6,0,5,8,10,7,2] [] Required := by
  refine priced 6 [(1,p 0x2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step95964 : Forces 13 101 10 [3,1,0,0,0,6,0,5,8,0,7,2] [] Required := by
  refine splitGap ?_ step160662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160663⟩, step160664⟩, step160665⟩, True.intro⟩, step160666⟩, True.intro⟩, True.intro⟩, step160667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46770 : Forces 13 101 9 [3,1,0,0,0,6,0,5,8,0,7,2] [] Required := by
  refine advance 10 12 ?_ step95964
  decide +kernel

theorem step160668 : Forces 13 101 11 [3,1,0,0,0,6,0,5,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step160669 : Forces 13 101 11 [3,1,10,0,0,6,0,5,0,8,7,2] [] Required := by
  refine priced 10000 [(435,p 0xc94941120e61a68841842082102),(435,p 0xa92941120e61a68841842082102),(434,p 0xa92941120e61a58841842082102),(1087,p 0xa9294111ce61a2108),(1522,p 0x4a521ce71a2108)] ?_
  decide +kernel

theorem step245307 : Forces 13 101 12 [3,1,0,10,0,6,0,5,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step245308 : Forces 13 101 12 [3,1,11,10,0,6,0,5,0,8,7,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step245309 : Forces 13 101 12 [3,1,0,10,11,6,0,5,0,8,7,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step245310 : Forces 13 101 12 [3,1,0,10,0,6,11,5,0,8,7,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step245311 : Forces 13 101 12 [3,1,0,10,0,6,0,5,11,8,7,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step160670 : Forces 13 101 11 [3,1,0,10,0,6,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step245307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245308⟩, True.intro⟩, step245309⟩, True.intro⟩, step245310⟩, True.intro⟩, step245311⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245312 : Forces 13 101 12 [3,1,0,0,10,6,0,5,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step245313 : Forces 13 101 12 [3,1,11,0,10,6,0,5,0,8,7,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step341282 : Forces 13 101 13 [3,1,0,11,10,6,0,5,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step341283 : Forces 13 101 13 [3,1,12,11,10,6,0,5,0,8,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step341284 : Forces 13 101 13 [3,1,0,11,10,6,12,5,0,8,7,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step341285 : Forces 13 101 13 [3,1,0,11,10,6,0,5,12,8,7,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step245314 : Forces 13 101 12 [3,1,0,11,10,6,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step341282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341283⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341284⟩, True.intro⟩, step341285⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245315 : Forces 13 101 12 [3,1,0,0,10,6,11,5,0,8,7,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step245316 : Forces 13 101 12 [3,1,0,0,10,6,0,5,11,8,7,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step160671 : Forces 13 101 11 [3,1,0,0,10,6,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step245312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245313⟩, step245314⟩, True.intro⟩, True.intro⟩, step245315⟩, True.intro⟩, step245316⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160672 : Forces 13 101 11 [3,1,0,0,0,6,10,5,0,8,7,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step160673 : Forces 13 101 11 [3,1,0,0,0,6,0,5,10,8,7,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step95965 : Forces 13 101 10 [3,1,0,0,0,6,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step160668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160669⟩, step160670⟩, step160671⟩, True.intro⟩, step160672⟩, True.intro⟩, step160673⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46771 : Forces 13 101 9 [3,1,0,0,0,6,0,5,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step95965
  decide +kernel

theorem step20426 : Forces 13 101 8 [3,1,0,0,0,6,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step46765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46766⟩, step46767⟩, step46768⟩, True.intro⟩, step46769⟩, True.intro⟩, step46770⟩, step46771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20427 : Forces 13 101 8 [3,1,0,0,0,0,6,5,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19659312812939344f2c518828c2),(1,p 0x1965925281293913cd24418820c2),(1,p 0xcb2992940f34b1c318818c2)] ?_
  decide +kernel

theorem step20428 : Forces 13 101 8 [3,1,7,0,0,0,6,5,0,0,0,2] [] Required := by
  refine collision 0 3 6 8 11 ?_
  decide +kernel

end Pure13L101
