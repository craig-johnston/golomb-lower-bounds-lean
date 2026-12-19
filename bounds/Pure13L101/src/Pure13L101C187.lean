import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24566 : Forces 13 101 9 [1,2,0,0,0,6,0,7,0,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step24567 : Forces 13 101 9 [1,2,8,0,0,6,0,7,0,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x2a4a521ce7162108)] ?_
  decide +kernel

theorem step106473 : Forces 13 101 11 [1,2,0,8,0,6,0,7,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step106474 : Forces 13 101 11 [1,2,10,8,0,6,0,7,0,0,5,4] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step172254 : Forces 13 101 12 [1,2,0,8,10,6,0,7,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step172255 : Forces 13 101 12 [1,2,11,8,10,6,0,7,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step172256 : Forces 13 101 12 [1,2,0,8,10,6,11,7,0,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step172257 : Forces 13 101 12 [1,2,0,8,10,6,0,7,11,0,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step172258 : Forces 13 101 12 [1,2,0,8,10,6,0,7,0,11,5,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step106475 : Forces 13 101 11 [1,2,0,8,10,6,0,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step172254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172255⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172256⟩, True.intro⟩, step172257⟩, step172258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172259 : Forces 13 101 12 [1,2,0,8,0,6,10,7,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step172260 : Forces 13 101 12 [1,2,11,8,0,6,10,7,0,0,5,4] [] Required := by
  refine priced 10000 [(3333,p 0x194c94a0314a),(1667,p 0x94a4314a),(1667,p 0x4a52)] ?_
  decide +kernel

theorem step172261 : Forces 13 101 12 [1,2,0,8,11,6,10,7,0,0,5,4] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step260184 : Forces 13 101 13 [1,2,0,8,0,6,10,7,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step260185 : Forces 13 101 13 [1,2,12,8,0,6,10,7,11,0,5,4] [] Required := by
  refine collision 0 4 5 8 23 ?_
  decide +kernel

theorem step260186 : Forces 13 101 13 [1,2,0,8,12,6,10,7,11,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step260187 : Forces 13 101 13 [1,2,0,8,0,6,10,7,11,12,5,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step172262 : Forces 13 101 12 [1,2,0,8,0,6,10,7,11,0,5,4] [] Required := by
  refine splitGap ?_ step260184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260185⟩, True.intro⟩, step260186⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172263 : Forces 13 101 12 [1,2,0,8,0,6,10,7,0,11,5,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step106476 : Forces 13 101 11 [1,2,0,8,0,6,10,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step172259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172260⟩, True.intro⟩, step172261⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172262⟩, step172263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172264 : Forces 13 101 12 [1,2,0,8,0,6,0,7,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step172265 : Forces 13 101 12 [1,2,11,8,0,6,0,7,10,0,5,4] [] Required := by
  refine priced 4 [(1,p 0xc94a49120e61a3148)] ?_
  decide +kernel

theorem step172266 : Forces 13 101 12 [1,2,0,8,11,6,0,7,10,0,5,4] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step172267 : Forces 13 101 12 [1,2,0,8,0,6,11,7,10,0,5,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step260188 : Forces 13 101 13 [1,2,0,8,0,6,0,7,10,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step260189 : Forces 13 101 13 [1,2,12,8,0,6,0,7,10,11,5,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step260190 : Forces 13 101 13 [1,2,0,8,12,6,0,7,10,11,5,4] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step352032 : Forces 13 101 14 [1,2,0,8,0,6,12,7,10,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step352033 : Forces 13 101 14 [1,2,13,8,0,6,12,7,10,11,5,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step352034 : Forces 13 101 14 [1,2,0,8,13,6,12,7,10,11,5,4] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step260191 : Forces 13 101 13 [1,2,0,8,0,6,12,7,10,11,5,4] [] Required := by
  refine splitGap ?_ step352032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352033⟩, True.intro⟩, step352034⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172268 : Forces 13 101 12 [1,2,0,8,0,6,0,7,10,11,5,4] [] Required := by
  refine splitGap ?_ step260188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260189⟩, True.intro⟩, step260190⟩, True.intro⟩, step260191⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106477 : Forces 13 101 11 [1,2,0,8,0,6,0,7,10,0,5,4] [] Required := by
  refine splitGap ?_ step172264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172265⟩, True.intro⟩, step172266⟩, True.intro⟩, step172267⟩, True.intro⟩, True.intro⟩, step172268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172269 : Forces 13 101 12 [1,2,0,8,0,6,0,7,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step172270 : Forces 13 101 12 [1,2,11,8,0,6,0,7,0,10,5,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step172271 : Forces 13 101 12 [1,2,0,8,11,6,0,7,0,10,5,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step260192 : Forces 13 101 13 [1,2,0,8,0,6,11,7,0,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step260193 : Forces 13 101 13 [1,2,12,8,0,6,11,7,0,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step260194 : Forces 13 101 13 [1,2,0,8,12,6,11,7,0,10,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step260195 : Forces 13 101 13 [1,2,0,8,0,6,11,7,12,10,5,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step172272 : Forces 13 101 12 [1,2,0,8,0,6,11,7,0,10,5,4] [] Required := by
  refine splitGap ?_ step260192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260193⟩, True.intro⟩, step260194⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260195⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260196 : Forces 13 101 13 [1,2,0,8,0,6,0,7,11,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step260197 : Forces 13 101 13 [1,2,12,8,0,6,0,7,11,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step260198 : Forces 13 101 13 [1,2,0,8,12,6,0,7,11,10,5,4] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step260199 : Forces 13 101 13 [1,2,0,8,0,6,12,7,11,10,5,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step172273 : Forces 13 101 12 [1,2,0,8,0,6,0,7,11,10,5,4] [] Required := by
  refine splitGap ?_ step260196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260197⟩, True.intro⟩, step260198⟩, True.intro⟩, step260199⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106478 : Forces 13 101 11 [1,2,0,8,0,6,0,7,0,10,5,4] [] Required := by
  refine splitGap ?_ step172269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172270⟩, True.intro⟩, step172271⟩, True.intro⟩, step172272⟩, True.intro⟩, step172273⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54996 : Forces 13 101 10 [1,2,0,8,0,6,0,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step106473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106474⟩, True.intro⟩, step106475⟩, True.intro⟩, step106476⟩, True.intro⟩, step106477⟩, step106478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24568 : Forces 13 101 9 [1,2,0,8,0,6,0,7,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step54996
  decide +kernel

theorem step106479 : Forces 13 101 11 [1,2,0,0,8,6,0,7,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step106480 : Forces 13 101 11 [1,2,10,0,8,6,0,7,0,0,5,4] [] Required := by
  refine priced 1 [(1,p 0xa92948739c2108)] ?_
  decide +kernel

theorem step172274 : Forces 13 101 12 [1,2,0,10,8,6,0,7,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step172275 : Forces 13 101 12 [1,2,11,10,8,6,0,7,0,0,5,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step172276 : Forces 13 101 12 [1,2,0,10,8,6,11,7,0,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step172277 : Forces 13 101 12 [1,2,0,10,8,6,0,7,11,0,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step260200 : Forces 13 101 13 [1,2,0,10,8,6,0,7,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step260201 : Forces 13 101 13 [1,2,12,10,8,6,0,7,0,11,5,4] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step260202 : Forces 13 101 13 [1,2,0,10,8,6,12,7,0,11,5,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step352035 : Forces 13 101 14 [1,2,0,10,8,6,0,7,12,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step352036 : Forces 13 101 14 [1,2,13,10,8,6,0,7,12,11,5,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step352037 : Forces 13 101 14 [1,2,0,10,8,6,13,7,12,11,5,4] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step260203 : Forces 13 101 13 [1,2,0,10,8,6,0,7,12,11,5,4] [] Required := by
  refine splitGap ?_ step352035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352036⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352037⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172278 : Forces 13 101 12 [1,2,0,10,8,6,0,7,0,11,5,4] [] Required := by
  refine splitGap ?_ step260200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260201⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260202⟩, True.intro⟩, step260203⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106481 : Forces 13 101 11 [1,2,0,10,8,6,0,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step172274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172275⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172276⟩, True.intro⟩, step172277⟩, step172278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172279 : Forces 13 101 12 [1,2,0,0,8,6,10,7,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step172280 : Forces 13 101 12 [1,2,11,0,8,6,10,7,0,0,5,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step260204 : Forces 13 101 13 [1,2,0,11,8,6,10,7,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step260205 : Forces 13 101 13 [1,2,12,11,8,6,10,7,0,0,5,4] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step260206 : Forces 13 101 13 [1,2,0,11,8,6,10,7,12,0,5,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step260207 : Forces 13 101 13 [1,2,0,11,8,6,10,7,0,12,5,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step172281 : Forces 13 101 12 [1,2,0,11,8,6,10,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step260204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260205⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260206⟩, step260207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260208 : Forces 13 101 13 [1,2,0,0,8,6,10,7,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step260209 : Forces 13 101 13 [1,2,12,0,8,6,10,7,11,0,5,4] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step352038 : Forces 13 101 14 [1,2,0,12,8,6,10,7,11,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352039 : Forces 13 101 14 [1,2,13,12,8,6,10,7,11,0,5,4] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step352040 : Forces 13 101 14 [1,2,0,12,8,6,10,7,11,13,5,4] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step260210 : Forces 13 101 13 [1,2,0,12,8,6,10,7,11,0,5,4] [] Required := by
  refine splitGap ?_ step352038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352039⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260211 : Forces 13 101 13 [1,2,0,0,8,6,10,7,11,12,5,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step172282 : Forces 13 101 12 [1,2,0,0,8,6,10,7,11,0,5,4] [] Required := by
  refine splitGap ?_ step260208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260209⟩, step260210⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172283 : Forces 13 101 12 [1,2,0,0,8,6,10,7,0,11,5,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step106482 : Forces 13 101 11 [1,2,0,0,8,6,10,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step172279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172280⟩, step172281⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172282⟩, step172283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172284 : Forces 13 101 12 [1,2,0,0,8,6,0,7,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step172285 : Forces 13 101 12 [1,2,11,0,8,6,0,7,10,0,5,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step260212 : Forces 13 101 13 [1,2,0,11,8,6,0,7,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step260213 : Forces 13 101 13 [1,2,12,11,8,6,0,7,10,0,5,4] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step260214 : Forces 13 101 13 [1,2,0,11,8,6,12,7,10,0,5,4] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step260215 : Forces 13 101 13 [1,2,0,11,8,6,0,7,10,12,5,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step172286 : Forces 13 101 12 [1,2,0,11,8,6,0,7,10,0,5,4] [] Required := by
  refine splitGap ?_ step260212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260213⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260214⟩, True.intro⟩, True.intro⟩, step260215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172287 : Forces 13 101 12 [1,2,0,0,8,6,11,7,10,0,5,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step260216 : Forces 13 101 13 [1,2,0,0,8,6,0,7,10,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step260217 : Forces 13 101 13 [1,2,12,0,8,6,0,7,10,11,5,4] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step260218 : Forces 13 101 13 [1,2,0,12,8,6,0,7,10,11,5,4] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step260219 : Forces 13 101 13 [1,2,0,0,8,6,12,7,10,11,5,4] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step172288 : Forces 13 101 12 [1,2,0,0,8,6,0,7,10,11,5,4] [] Required := by
  refine splitGap ?_ step260216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260217⟩, step260218⟩, True.intro⟩, True.intro⟩, step260219⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106483 : Forces 13 101 11 [1,2,0,0,8,6,0,7,10,0,5,4] [] Required := by
  refine splitGap ?_ step172284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172285⟩, step172286⟩, True.intro⟩, True.intro⟩, step172287⟩, True.intro⟩, True.intro⟩, step172288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172289 : Forces 13 101 12 [1,2,0,0,8,6,0,7,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step172290 : Forces 13 101 12 [1,2,11,0,8,6,0,7,0,10,5,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step172291 : Forces 13 101 12 [1,2,0,11,8,6,0,7,0,10,5,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step260220 : Forces 13 101 13 [1,2,0,0,8,6,11,7,0,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step260221 : Forces 13 101 13 [1,2,12,0,8,6,11,7,0,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step352041 : Forces 13 101 14 [1,2,0,12,8,6,11,7,0,10,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step352042 : Forces 13 101 14 [1,2,13,12,8,6,11,7,0,10,5,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step352043 : Forces 13 101 14 [1,2,0,12,8,6,11,7,13,10,5,4] [] Required := by
  refine collision 4 8 8 12 32 ?_
  decide +kernel

theorem step260222 : Forces 13 101 13 [1,2,0,12,8,6,11,7,0,10,5,4] [] Required := by
  refine splitGap ?_ step352041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352042⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352043⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260223 : Forces 13 101 13 [1,2,0,0,8,6,11,7,12,10,5,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step172292 : Forces 13 101 12 [1,2,0,0,8,6,11,7,0,10,5,4] [] Required := by
  refine splitGap ?_ step260220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260221⟩, step260222⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260223⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260224 : Forces 13 101 13 [1,2,0,0,8,6,0,7,11,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step260225 : Forces 13 101 13 [1,2,12,0,8,6,0,7,11,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step260226 : Forces 13 101 13 [1,2,0,12,8,6,0,7,11,10,5,4] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step260227 : Forces 13 101 13 [1,2,0,0,8,6,12,7,11,10,5,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step172293 : Forces 13 101 12 [1,2,0,0,8,6,0,7,11,10,5,4] [] Required := by
  refine splitGap ?_ step260224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260225⟩, step260226⟩, True.intro⟩, True.intro⟩, step260227⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106484 : Forces 13 101 11 [1,2,0,0,8,6,0,7,0,10,5,4] [] Required := by
  refine splitGap ?_ step172289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172290⟩, step172291⟩, True.intro⟩, True.intro⟩, step172292⟩, True.intro⟩, step172293⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54997 : Forces 13 101 10 [1,2,0,0,8,6,0,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step106479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106480⟩, step106481⟩, True.intro⟩, True.intro⟩, step106482⟩, True.intro⟩, step106483⟩, step106484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24569 : Forces 13 101 9 [1,2,0,0,8,6,0,7,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step54997
  decide +kernel

theorem step106485 : Forces 13 101 11 [1,2,0,0,0,6,8,7,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step106486 : Forces 13 101 11 [1,2,10,0,0,6,8,7,0,0,5,4] [] Required := by
  refine priced 10001 [(1667,p 0xcaa4a5025271e58841842082102),(1666,p 0x55325281a2108)] ?_
  decide +kernel

theorem step172294 : Forces 13 101 12 [1,2,0,10,0,6,8,7,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step172295 : Forces 13 101 12 [1,2,11,10,0,6,8,7,0,0,5,4] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step172296 : Forces 13 101 12 [1,2,0,10,11,6,8,7,0,0,5,4] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step260228 : Forces 13 101 13 [1,2,0,10,0,6,8,7,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step260229 : Forces 13 101 13 [1,2,12,10,0,6,8,7,11,0,5,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step260230 : Forces 13 101 13 [1,2,0,10,12,6,8,7,11,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step260231 : Forces 13 101 13 [1,2,0,10,0,6,8,7,11,12,5,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step172297 : Forces 13 101 12 [1,2,0,10,0,6,8,7,11,0,5,4] [] Required := by
  refine splitGap ?_ step260228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260229⟩, True.intro⟩, step260230⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260232 : Forces 13 101 13 [1,2,0,10,0,6,8,7,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step260233 : Forces 13 101 13 [1,2,12,10,0,6,8,7,0,11,5,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step352044 : Forces 13 101 14 [1,2,0,10,12,6,8,7,0,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step352045 : Forces 13 101 14 [1,2,13,10,12,6,8,7,0,11,5,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step352046 : Forces 13 101 14 [1,2,0,10,12,6,8,7,13,11,5,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step260234 : Forces 13 101 13 [1,2,0,10,12,6,8,7,0,11,5,4] [] Required := by
  refine splitGap ?_ step352044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352045⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352046⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260235 : Forces 13 101 13 [1,2,0,10,0,6,8,7,12,11,5,4] [] Required := by
  refine priced 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step172298 : Forces 13 101 12 [1,2,0,10,0,6,8,7,0,11,5,4] [] Required := by
  refine splitGap ?_ step260232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260233⟩, True.intro⟩, step260234⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260235⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106487 : Forces 13 101 11 [1,2,0,10,0,6,8,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step172294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172295⟩, True.intro⟩, step172296⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172297⟩, step172298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172299 : Forces 13 101 12 [1,2,0,0,10,6,8,7,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step172300 : Forces 13 101 12 [1,2,11,0,10,6,8,7,0,0,5,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step172301 : Forces 13 101 12 [1,2,0,11,10,6,8,7,0,0,5,4] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step260236 : Forces 13 101 13 [1,2,0,0,10,6,8,7,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step260237 : Forces 13 101 13 [1,2,12,0,10,6,8,7,11,0,5,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step352047 : Forces 13 101 14 [1,2,0,12,10,6,8,7,11,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352048 : Forces 13 101 14 [1,2,13,12,10,6,8,7,11,0,5,4] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step352049 : Forces 13 101 14 [1,2,0,12,10,6,8,7,11,13,5,4] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step260238 : Forces 13 101 13 [1,2,0,12,10,6,8,7,11,0,5,4] [] Required := by
  refine splitGap ?_ step352047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352048⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260239 : Forces 13 101 13 [1,2,0,0,10,6,8,7,11,12,5,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step172302 : Forces 13 101 12 [1,2,0,0,10,6,8,7,11,0,5,4] [] Required := by
  refine splitGap ?_ step260236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260237⟩, step260238⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172303 : Forces 13 101 12 [1,2,0,0,10,6,8,7,0,11,5,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step106488 : Forces 13 101 11 [1,2,0,0,10,6,8,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step172299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172300⟩, step172301⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172302⟩, step172303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172304 : Forces 13 101 12 [1,2,0,0,0,6,8,7,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step172305 : Forces 13 101 12 [1,2,11,0,0,6,8,7,10,0,5,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step260240 : Forces 13 101 13 [1,2,0,11,0,6,8,7,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step260241 : Forces 13 101 13 [1,2,12,11,0,6,8,7,10,0,5,4] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step352050 : Forces 13 101 14 [1,2,0,11,12,6,8,7,10,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352051 : Forces 13 101 14 [1,2,13,11,12,6,8,7,10,0,5,4] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step352052 : Forces 13 101 14 [1,2,0,11,12,6,8,7,10,13,5,4] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step260242 : Forces 13 101 13 [1,2,0,11,12,6,8,7,10,0,5,4] [] Required := by
  refine splitGap ?_ step352050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352051⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260243 : Forces 13 101 13 [1,2,0,11,0,6,8,7,10,12,5,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step172306 : Forces 13 101 12 [1,2,0,11,0,6,8,7,10,0,5,4] [] Required := by
  refine splitGap ?_ step260240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260241⟩, True.intro⟩, step260242⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172307 : Forces 13 101 12 [1,2,0,0,11,6,8,7,10,0,5,4] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step172308 : Forces 13 101 12 [1,2,0,0,0,6,8,7,10,11,5,4] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step106489 : Forces 13 101 11 [1,2,0,0,0,6,8,7,10,0,5,4] [] Required := by
  refine splitGap ?_ step172304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172305⟩, step172306⟩, step172307⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106490 : Forces 13 101 11 [1,2,0,0,0,6,8,7,0,10,5,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step54998 : Forces 13 101 10 [1,2,0,0,0,6,8,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step106485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106486⟩, step106487⟩, step106488⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106489⟩, step106490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24570 : Forces 13 101 9 [1,2,0,0,0,6,8,7,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step54998
  decide +kernel

theorem step106491 : Forces 13 101 11 [1,2,0,0,0,6,0,7,8,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step106492 : Forces 13 101 11 [1,2,10,0,0,6,0,7,8,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x52941ce7162108)] ?_
  decide +kernel

theorem step172309 : Forces 13 101 12 [1,2,0,10,0,6,0,7,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step260244 : Forces 13 101 13 [1,2,11,10,0,6,0,7,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step260245 : Forces 13 101 13 [1,2,11,10,12,6,0,7,8,0,5,4] [] Required := by
  refine priced 9999 [(1111,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step444639 : Forces 13 101 17 [1,2,11,10,0,6,12,7,8,0,5,4] [16] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step449301 : Forces 13 101 18 [1,2,11,10,16,6,12,7,8,0,5,4] [17] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step449302 : Forces 13 101 18 [1,2,11,10,16,6,12,7,8,17,5,4] [] Required := by
  refine collision 3 5 9 12 26 ?_
  decide +kernel

theorem step444640 : Forces 13 101 17 [1,2,11,10,16,6,12,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step449301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step444641 : Forces 13 101 17 [1,2,11,10,0,6,12,7,8,16,5,4] [] Required := by
  refine collision 5 8 9 12 25 ?_
  decide +kernel

theorem step432724 : Forces 13 101 16 [1,2,11,10,0,6,12,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step444639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444640⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405361 : Forces 13 101 15 [1,2,11,10,0,6,12,7,8,0,5,4] [] Required := by
  refine advance 7 9 ?_ step432724
  decide +kernel

theorem step352053 : Forces 13 101 14 [1,2,11,10,0,6,12,7,8,0,5,4] [] Required := by
  refine advance 0 3 ?_ step405361
  decide +kernel

theorem step260246 : Forces 13 101 13 [1,2,11,10,0,6,12,7,8,0,5,4] [] Required := by
  refine advance 1 3 ?_ step352053
  decide +kernel

theorem step260247 : Forces 13 101 13 [1,2,11,10,0,6,0,7,8,12,5,4] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step172310 : Forces 13 101 12 [1,2,11,10,0,6,0,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step260244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260245⟩, True.intro⟩, step260246⟩, True.intro⟩, True.intro⟩, step260247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260248 : Forces 13 101 13 [1,2,0,10,11,6,0,7,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step260249 : Forces 13 101 13 [1,2,12,10,11,6,0,7,8,0,5,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step260250 : Forces 13 101 13 [1,2,0,10,11,6,12,7,8,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step260251 : Forces 13 101 13 [1,2,0,10,11,6,0,7,8,12,5,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step172311 : Forces 13 101 12 [1,2,0,10,11,6,0,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step260248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260249⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260250⟩, True.intro⟩, True.intro⟩, step260251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260252 : Forces 13 101 13 [1,2,0,10,0,6,11,7,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step260253 : Forces 13 101 13 [1,2,12,10,0,6,11,7,8,0,5,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step260254 : Forces 13 101 13 [1,2,0,10,12,6,11,7,8,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step260255 : Forces 13 101 13 [1,2,0,10,0,6,11,7,8,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step172312 : Forces 13 101 12 [1,2,0,10,0,6,11,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step260252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260253⟩, True.intro⟩, step260254⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172313 : Forces 13 101 12 [1,2,0,10,0,6,0,7,8,11,5,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step106493 : Forces 13 101 11 [1,2,0,10,0,6,0,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step172309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172310⟩, True.intro⟩, step172311⟩, True.intro⟩, step172312⟩, True.intro⟩, True.intro⟩, step172313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172314 : Forces 13 101 12 [1,2,0,0,10,6,0,7,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step172315 : Forces 13 101 12 [1,2,11,0,10,6,0,7,8,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step260256 : Forces 13 101 13 [1,2,0,11,10,6,0,7,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step260257 : Forces 13 101 13 [1,2,12,11,10,6,0,7,8,0,5,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step260258 : Forces 13 101 13 [1,2,0,11,10,6,12,7,8,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step260259 : Forces 13 101 13 [1,2,0,11,10,6,0,7,8,12,5,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step172316 : Forces 13 101 12 [1,2,0,11,10,6,0,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step260256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260257⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260258⟩, True.intro⟩, True.intro⟩, step260259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260260 : Forces 13 101 13 [1,2,0,0,10,6,11,7,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step260261 : Forces 13 101 13 [1,2,12,0,10,6,11,7,8,0,5,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step352054 : Forces 13 101 14 [1,2,0,12,10,6,11,7,8,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352055 : Forces 13 101 14 [1,2,13,12,10,6,11,7,8,0,5,4] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step352056 : Forces 13 101 14 [1,2,0,12,10,6,11,7,8,13,5,4] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step260262 : Forces 13 101 13 [1,2,0,12,10,6,11,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step352054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352055⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260263 : Forces 13 101 13 [1,2,0,0,10,6,11,7,8,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step172317 : Forces 13 101 12 [1,2,0,0,10,6,11,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step260260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260261⟩, step260262⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172318 : Forces 13 101 12 [1,2,0,0,10,6,0,7,8,11,5,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step106494 : Forces 13 101 11 [1,2,0,0,10,6,0,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step172314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172315⟩, step172316⟩, True.intro⟩, True.intro⟩, step172317⟩, True.intro⟩, True.intro⟩, step172318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172319 : Forces 13 101 12 [1,2,0,0,0,6,10,7,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step172320 : Forces 13 101 12 [1,2,11,0,0,6,10,7,8,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x294a162108)] ?_
  decide +kernel

theorem step260264 : Forces 13 101 13 [1,2,0,11,0,6,10,7,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step260265 : Forces 13 101 13 [1,2,12,11,0,6,10,7,8,0,5,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step260266 : Forces 13 101 13 [1,2,0,11,12,6,10,7,8,0,5,4] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step260267 : Forces 13 101 13 [1,2,0,11,0,6,10,7,8,12,5,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step172321 : Forces 13 101 12 [1,2,0,11,0,6,10,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step260264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260265⟩, True.intro⟩, step260266⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172322 : Forces 13 101 12 [1,2,0,0,11,6,10,7,8,0,5,4] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step172323 : Forces 13 101 12 [1,2,0,0,0,6,10,7,8,11,5,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step106495 : Forces 13 101 11 [1,2,0,0,0,6,10,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step172319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172320⟩, step172321⟩, step172322⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106496 : Forces 13 101 11 [1,2,0,0,0,6,0,7,8,10,5,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step54999 : Forces 13 101 10 [1,2,0,0,0,6,0,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step106491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106492⟩, step106493⟩, step106494⟩, True.intro⟩, step106495⟩, True.intro⟩, True.intro⟩, step106496⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24571 : Forces 13 101 9 [1,2,0,0,0,6,0,7,8,0,5,4] [] Required := by
  refine advance 10 12 ?_ step54999
  decide +kernel

theorem step106497 : Forces 13 101 11 [1,2,0,0,0,6,0,7,0,8,5,4] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step106498 : Forces 13 101 11 [1,2,10,0,0,6,0,7,0,8,5,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step172324 : Forces 13 101 12 [1,2,0,10,0,6,0,7,0,8,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step172325 : Forces 13 101 12 [1,2,11,10,0,6,0,7,0,8,5,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step172326 : Forces 13 101 12 [1,2,0,10,11,6,0,7,0,8,5,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step172327 : Forces 13 101 12 [1,2,0,10,0,6,11,7,0,8,5,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step172328 : Forces 13 101 12 [1,2,0,10,0,6,0,7,11,8,5,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step106499 : Forces 13 101 11 [1,2,0,10,0,6,0,7,0,8,5,4] [] Required := by
  refine splitGap ?_ step172324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172325⟩, True.intro⟩, step172326⟩, True.intro⟩, step172327⟩, True.intro⟩, step172328⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172329 : Forces 13 101 12 [1,2,0,0,10,6,0,7,0,8,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step172330 : Forces 13 101 12 [1,2,11,0,10,6,0,7,0,8,5,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step260268 : Forces 13 101 13 [1,2,0,11,10,6,0,7,0,8,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step260269 : Forces 13 101 13 [1,2,12,11,10,6,0,7,0,8,5,4] [] Required := by
  refine priced 1 [(1,p 0x94a439ce)] ?_
  decide +kernel

theorem step405362 : Forces 13 101 15 [1,2,0,11,10,6,12,7,0,8,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405363 : Forces 13 101 15 [1,2,14,11,10,6,12,7,0,8,5,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step405364 : Forces 13 101 15 [1,2,0,11,10,6,12,7,14,8,5,4] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step352057 : Forces 13 101 14 [1,2,0,11,10,6,12,7,0,8,5,4] [] Required := by
  refine splitGap ?_ step405362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405363⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405364⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260270 : Forces 13 101 13 [1,2,0,11,10,6,12,7,0,8,5,4] [] Required := by
  refine advance 9 11 ?_ step352057
  decide +kernel

theorem step260271 : Forces 13 101 13 [1,2,0,11,10,6,0,7,12,8,5,4] [] Required := by
  refine collision 3 6 7 10 27 ?_
  decide +kernel

theorem step172331 : Forces 13 101 12 [1,2,0,11,10,6,0,7,0,8,5,4] [] Required := by
  refine splitGap ?_ step260268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260269⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260270⟩, True.intro⟩, step260271⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172332 : Forces 13 101 12 [1,2,0,0,10,6,11,7,0,8,5,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step172333 : Forces 13 101 12 [1,2,0,0,10,6,0,7,11,8,5,4] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step106500 : Forces 13 101 11 [1,2,0,0,10,6,0,7,0,8,5,4] [] Required := by
  refine splitGap ?_ step172329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172330⟩, step172331⟩, True.intro⟩, True.intro⟩, step172332⟩, True.intro⟩, step172333⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106501 : Forces 13 101 11 [1,2,0,0,0,6,10,7,0,8,5,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step106502 : Forces 13 101 11 [1,2,0,0,0,6,0,7,10,8,5,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step55000 : Forces 13 101 10 [1,2,0,0,0,6,0,7,0,8,5,4] [] Required := by
  refine splitGap ?_ step106497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106498⟩, step106499⟩, step106500⟩, True.intro⟩, step106501⟩, True.intro⟩, step106502⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24572 : Forces 13 101 9 [1,2,0,0,0,6,0,7,0,8,5,4] [] Required := by
  refine advance 10 12 ?_ step55000
  decide +kernel

theorem step11058 : Forces 13 101 8 [1,2,0,0,0,6,0,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step24566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24567⟩, step24568⟩, step24569⟩, True.intro⟩, step24570⟩, True.intro⟩, step24571⟩, step24572⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
