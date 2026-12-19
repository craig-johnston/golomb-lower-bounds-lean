import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32449 : Forces 13 101 9 [1,3,0,0,0,5,0,7,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step69310 : Forces 13 101 10 [1,3,8,0,0,5,0,7,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step69311 : Forces 13 101 10 [1,3,8,9,0,5,0,7,0,6,0,2] [] Required := by
  refine priced 10000 [(294,p 0x3262d464c4a0a94731120a40c51862883142),(294,p 0xc98b51929282641cc3462902946),(294,p 0x64c5a8a94941320e61a2948),(294,p 0x64c5a8a9494111ce61a2948),(883,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step126229 : Forces 13 101 11 [1,3,8,0,9,5,0,7,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step126230 : Forces 13 101 11 [1,3,8,10,9,5,0,7,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step369609 : Forces 13 101 14 [1,3,8,0,9,5,10,7,0,6,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step369610 : Forces 13 101 14 [1,3,8,13,9,5,10,7,0,6,0,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step369611 : Forces 13 101 14 [1,3,8,0,9,5,10,7,13,6,0,2] [] Required := by
  refine priced 10005 [(556,p 0x19316a18b48c5a078c41862083102),(2777,p 0xc5ac2108)] ?_
  decide +kernel

theorem step369612 : Forces 13 101 14 [1,3,8,0,9,5,10,7,0,6,13,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step290370 : Forces 13 101 13 [1,3,8,0,9,5,10,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step369609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step369610⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369611⟩, True.intro⟩, step369612⟩, True.intro⟩
  decide +kernel

theorem step200180 : Forces 13 101 12 [1,3,8,0,9,5,10,7,0,6,0,2] [] Required := by
  refine advance 0 3 ?_ step290370
  decide +kernel

theorem step126231 : Forces 13 101 11 [1,3,8,0,9,5,10,7,0,6,0,2] [] Required := by
  refine advance 1 3 ?_ step200180
  decide +kernel

theorem step126232 : Forces 13 101 11 [1,3,8,0,9,5,0,7,10,6,0,2] [] Required := by
  refine priced 10003 [(741,p 0x19316a18b48c5a0a94730839468c41862083102),(740,p 0x3262d44473982108),(371,p 0xc96b50739c2108)] ?_
  decide +kernel

theorem step126233 : Forces 13 101 11 [1,3,8,0,9,5,0,7,0,6,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step69312 : Forces 13 101 10 [1,3,8,0,9,5,0,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step126229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126230⟩, True.intro⟩, True.intro⟩, step126231⟩, True.intro⟩, step126232⟩, True.intro⟩, step126233⟩, True.intro⟩
  decide +kernel

theorem step69313 : Forces 13 101 10 [1,3,8,0,0,5,9,7,0,6,0,2] [] Required := by
  refine priced 16 [(1,p 0x19316a2a525025272258841842082102),(2,p 0xc98b51529281e58841842082102),(1,p 0xc98b51525281e2108)] ?_
  decide +kernel

theorem step69314 : Forces 13 101 10 [1,3,8,0,0,5,0,7,9,6,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d4316918b41528e62268c41862083102),(2,p 0x3262d44473986922106)] ?_
  decide +kernel

theorem step69315 : Forces 13 101 10 [1,3,8,0,0,5,0,7,0,6,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step32450 : Forces 13 101 9 [1,3,8,0,0,5,0,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step69310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69311⟩, step69312⟩, True.intro⟩, step69313⟩, True.intro⟩, step69314⟩, True.intro⟩, step69315⟩, True.intro⟩
  decide +kernel

theorem step69316 : Forces 13 101 10 [1,3,0,8,0,5,0,7,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step69317 : Forces 13 101 10 [1,3,9,8,0,5,0,7,0,6,0,2] [] Required := by
  refine priced 10000 [(294,p 0x3262d464c4a0a94731120a40c51862883142),(294,p 0xc98b51929282641cc3462902946),(294,p 0x64c5a8a94941320e61a2948),(294,p 0x64c5a8a9494111ce61a2948),(883,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step126234 : Forces 13 101 11 [1,3,0,8,9,5,0,7,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step126235 : Forces 13 101 11 [1,3,10,8,9,5,0,7,0,6,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step126236 : Forces 13 101 11 [1,3,0,8,9,5,10,7,0,6,0,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step126237 : Forces 13 101 11 [1,3,0,8,9,5,0,7,10,6,0,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step200181 : Forces 13 101 12 [1,3,0,8,9,5,0,7,0,6,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step200182 : Forces 13 101 12 [1,3,11,8,9,5,0,7,0,6,10,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step200183 : Forces 13 101 12 [1,3,0,8,9,5,11,7,0,6,10,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step200184 : Forces 13 101 12 [1,3,0,8,9,5,0,7,11,6,10,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step126238 : Forces 13 101 11 [1,3,0,8,9,5,0,7,0,6,10,2] [] Required := by
  refine splitGap ?_ step200181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200182⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200183⟩, True.intro⟩, step200184⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69318 : Forces 13 101 10 [1,3,0,8,9,5,0,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step126234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126235⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126236⟩, True.intro⟩, step126237⟩, True.intro⟩, step126238⟩, True.intro⟩
  decide +kernel

theorem step126239 : Forces 13 101 11 [1,3,0,8,0,5,9,7,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step126240 : Forces 13 101 11 [1,3,10,8,0,5,9,7,0,6,0,2] [] Required := by
  refine collision 1 4 5 8 21 ?_
  decide +kernel

theorem step200185 : Forces 13 101 12 [1,3,0,8,10,5,9,7,0,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step200186 : Forces 13 101 12 [1,3,11,8,10,5,9,7,0,6,0,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step200187 : Forces 13 101 12 [1,3,0,8,10,5,9,7,11,6,0,2] [] Required := by
  refine collision 4 7 7 10 24 ?_
  decide +kernel

theorem step290371 : Forces 13 101 13 [1,3,0,8,10,5,9,7,0,6,11,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step290372 : Forces 13 101 13 [1,3,12,8,10,5,9,7,0,6,11,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step290373 : Forces 13 101 13 [1,3,0,8,10,5,9,7,12,6,11,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step200188 : Forces 13 101 12 [1,3,0,8,10,5,9,7,0,6,11,2] [] Required := by
  refine splitGap ?_ step290371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290372⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290373⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126241 : Forces 13 101 11 [1,3,0,8,10,5,9,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step200185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200186⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200187⟩, True.intro⟩, step200188⟩, True.intro⟩
  decide +kernel

theorem step126242 : Forces 13 101 11 [1,3,0,8,0,5,9,7,10,6,0,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step126243 : Forces 13 101 11 [1,3,0,8,0,5,9,7,0,6,10,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step69319 : Forces 13 101 10 [1,3,0,8,0,5,9,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step126239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126240⟩, True.intro⟩, step126241⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126242⟩, True.intro⟩, step126243⟩, True.intro⟩
  decide +kernel

theorem step126244 : Forces 13 101 11 [1,3,0,8,0,5,0,7,9,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62239482c518828c2),(1,p 0x19316a18b49320e61e314824418820c2),(1,p 0xc98b5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step126245 : Forces 13 101 11 [1,3,10,8,0,5,0,7,9,6,0,2] [] Required := by
  refine collision 0 4 7 10 22 ?_
  decide +kernel

theorem step126246 : Forces 13 101 11 [1,3,0,8,10,5,0,7,9,6,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step126247 : Forces 13 101 11 [1,3,0,8,0,5,10,7,9,6,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step126248 : Forces 13 101 11 [1,3,0,8,0,5,0,7,9,6,10,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step69320 : Forces 13 101 10 [1,3,0,8,0,5,0,7,9,6,0,2] [] Required := by
  refine splitGap ?_ step126244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126245⟩, True.intro⟩, step126246⟩, True.intro⟩, step126247⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126248⟩, True.intro⟩
  decide +kernel

theorem step126249 : Forces 13 101 11 [1,3,0,8,0,5,0,7,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step126250 : Forces 13 101 11 [1,3,10,8,0,5,0,7,0,6,9,2] [] Required := by
  refine priced 10001 [(227,p 0x1929282241cc3462902946),(455,p 0xc94941120e61a2948),(227,p 0xc9494111ce61a2948),(2046,p 0x99294111ce61a2948),(227,p 0x992940f1ce61a2948)] ?_
  decide +kernel

theorem step126251 : Forces 13 101 11 [1,3,0,8,10,5,0,7,0,6,9,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step126252 : Forces 13 101 11 [1,3,0,8,0,5,10,7,0,6,9,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step126253 : Forces 13 101 11 [1,3,0,8,0,5,0,7,10,6,9,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step69321 : Forces 13 101 10 [1,3,0,8,0,5,0,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step126249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126250⟩, True.intro⟩, step126251⟩, True.intro⟩, step126252⟩, True.intro⟩, step126253⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32451 : Forces 13 101 9 [1,3,0,8,0,5,0,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step69316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69317⟩, True.intro⟩, step69318⟩, True.intro⟩, step69319⟩, True.intro⟩, step69320⟩, True.intro⟩, step69321⟩, True.intro⟩
  decide +kernel

theorem step69322 : Forces 13 101 10 [1,3,0,0,8,5,0,7,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step69323 : Forces 13 101 10 [1,3,9,0,8,5,0,7,0,6,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step126254 : Forces 13 101 11 [1,3,0,9,8,5,0,7,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step126255 : Forces 13 101 11 [1,3,10,9,8,5,0,7,0,6,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step126256 : Forces 13 101 11 [1,3,0,9,8,5,10,7,0,6,0,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step126257 : Forces 13 101 11 [1,3,0,9,8,5,0,7,10,6,0,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step200189 : Forces 13 101 12 [1,3,0,9,8,5,0,7,0,6,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step200190 : Forces 13 101 12 [1,3,11,9,8,5,0,7,0,6,10,2] [] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step200191 : Forces 13 101 12 [1,3,0,9,8,5,11,7,0,6,10,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step200192 : Forces 13 101 12 [1,3,0,9,8,5,0,7,11,6,10,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step126258 : Forces 13 101 11 [1,3,0,9,8,5,0,7,0,6,10,2] [] Required := by
  refine splitGap ?_ step200189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200190⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200191⟩, True.intro⟩, step200192⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69324 : Forces 13 101 10 [1,3,0,9,8,5,0,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step126254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126255⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126256⟩, True.intro⟩, step126257⟩, True.intro⟩, step126258⟩, True.intro⟩
  decide +kernel

theorem step69325 : Forces 13 101 10 [1,3,0,0,8,5,9,7,0,6,0,2] [] Required := by
  refine priced 10000 [(357,p 0x3262d464c4a0524e29261292913c618830c2),(1072,p 0x64c5a8a92940d1c318818c2),(714,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step126259 : Forces 13 101 11 [1,3,0,0,8,5,0,7,9,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e610728f2c518828c2),(1,p 0x19316a18b49320e60e728d24418820c2),(1,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step126260 : Forces 13 101 11 [1,3,10,0,8,5,0,7,9,6,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step200193 : Forces 13 101 12 [1,3,0,10,8,5,0,7,9,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0992730839439c82c518828c2),(1,p 0x64c5a862d24c839839ca24418820c2),(1,p 0x19316a2239cc1c318818c2)] ?_
  decide +kernel

theorem step200194 : Forces 13 101 12 [1,3,11,10,8,5,0,7,9,6,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step200195 : Forces 13 101 12 [1,3,0,10,8,5,11,7,9,6,0,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step200196 : Forces 13 101 12 [1,3,0,10,8,5,0,7,9,6,11,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step126261 : Forces 13 101 11 [1,3,0,10,8,5,0,7,9,6,0,2] [] Required := by
  refine splitGap ?_ step200193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200194⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200195⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200196⟩, True.intro⟩
  decide +kernel

theorem step126262 : Forces 13 101 11 [1,3,0,0,8,5,10,7,9,6,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step126263 : Forces 13 101 11 [1,3,0,0,8,5,0,7,9,6,10,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step69326 : Forces 13 101 10 [1,3,0,0,8,5,0,7,9,6,0,2] [] Required := by
  refine splitGap ?_ step126259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126260⟩, step126261⟩, True.intro⟩, True.intro⟩, step126262⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126263⟩, True.intro⟩
  decide +kernel

theorem step126264 : Forces 13 101 11 [1,3,0,0,8,5,0,7,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step126265 : Forces 13 101 11 [1,3,10,0,8,5,0,7,0,6,9,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step290374 : Forces 13 101 13 [1,3,0,10,8,5,0,7,0,6,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step290375 : Forces 13 101 13 [1,3,12,10,8,5,0,7,0,6,9,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step290376 : Forces 13 101 13 [1,3,0,10,8,5,12,7,0,6,9,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step290377 : Forces 13 101 13 [1,3,0,10,8,5,0,7,12,6,9,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step200197 : Forces 13 101 12 [1,3,0,10,8,5,0,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step290374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290375⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290376⟩, True.intro⟩, step290377⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126266 : Forces 13 101 11 [1,3,0,10,8,5,0,7,0,6,9,2] [] Required := by
  refine advance 10 12 ?_ step200197
  decide +kernel

theorem step126267 : Forces 13 101 11 [1,3,0,0,8,5,10,7,0,6,9,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step126268 : Forces 13 101 11 [1,3,0,0,8,5,0,7,10,6,9,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step69327 : Forces 13 101 10 [1,3,0,0,8,5,0,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step126264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126265⟩, step126266⟩, True.intro⟩, True.intro⟩, step126267⟩, True.intro⟩, step126268⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32452 : Forces 13 101 9 [1,3,0,0,8,5,0,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step69322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69323⟩, step69324⟩, True.intro⟩, True.intro⟩, step69325⟩, True.intro⟩, step69326⟩, True.intro⟩, step69327⟩, True.intro⟩
  decide +kernel

theorem step69328 : Forces 13 101 10 [1,3,0,0,0,5,8,7,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step69329 : Forces 13 101 10 [1,3,9,0,0,5,8,7,0,6,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step126269 : Forces 13 101 11 [1,3,0,9,0,5,8,7,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step126270 : Forces 13 101 11 [1,3,10,9,0,5,8,7,0,6,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step126271 : Forces 13 101 11 [1,3,0,9,10,5,8,7,0,6,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step126272 : Forces 13 101 11 [1,3,0,9,0,5,8,7,10,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step200198 : Forces 13 101 12 [1,3,0,9,0,5,8,7,0,6,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step200199 : Forces 13 101 12 [1,3,11,9,0,5,8,7,0,6,10,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step200200 : Forces 13 101 12 [1,3,0,9,11,5,8,7,0,6,10,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step200201 : Forces 13 101 12 [1,3,0,9,0,5,8,7,11,6,10,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step126273 : Forces 13 101 11 [1,3,0,9,0,5,8,7,0,6,10,2] [] Required := by
  refine splitGap ?_ step200198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200199⟩, True.intro⟩, step200200⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200201⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69330 : Forces 13 101 10 [1,3,0,9,0,5,8,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step126269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126270⟩, True.intro⟩, step126271⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126272⟩, True.intro⟩, step126273⟩, True.intro⟩
  decide +kernel

theorem step69331 : Forces 13 101 10 [1,3,0,0,9,5,8,7,0,6,0,2] [] Required := by
  refine priced 10000 [(357,p 0x3262d464c4a0524e29261292913c618830c2),(1072,p 0x64c5a8a92940d1c318818c2),(714,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step69332 : Forces 13 101 10 [1,3,0,0,0,5,8,7,9,6,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step69333 : Forces 13 101 10 [1,3,0,0,0,5,8,7,0,6,9,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step32453 : Forces 13 101 9 [1,3,0,0,0,5,8,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step69328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69329⟩, step69330⟩, step69331⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69332⟩, True.intro⟩, step69333⟩, True.intro⟩
  decide +kernel

theorem step69334 : Forces 13 101 10 [1,3,0,0,0,5,0,7,8,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc44f2c518828c2),(1,p 0x3262d431692641cc3cd24418820c2),(1,p 0x19316a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step69335 : Forces 13 101 10 [1,3,9,0,0,5,0,7,8,6,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d4316918b41528e62268c41862083102),(2,p 0x3262d44473986922106)] ?_
  decide +kernel

theorem step69336 : Forces 13 101 10 [1,3,0,9,0,5,0,7,8,6,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d4316918b41524e622394834518828c2),(1,p 0x3262d4316918b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step69337 : Forces 13 101 10 [1,3,0,0,9,5,0,7,8,6,0,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step69338 : Forces 13 101 10 [1,3,0,0,0,5,9,7,8,6,0,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step69339 : Forces 13 101 10 [1,3,0,0,0,5,0,7,8,6,9,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step32454 : Forces 13 101 9 [1,3,0,0,0,5,0,7,8,6,0,2] [] Required := by
  refine splitGap ?_ step69334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69335⟩, step69336⟩, step69337⟩, True.intro⟩, step69338⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69339⟩, True.intro⟩
  decide +kernel

theorem step69340 : Forces 13 101 10 [1,3,0,0,0,5,0,7,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step69341 : Forces 13 101 10 [1,3,9,0,0,5,0,7,0,6,8,2] [] Required := by
  refine priced 9 [(1,p 0xa94941120e61a58841842082102),(1,p 0x2a4a504473986922106),(2,p 0x4a521ce71a2108)] ?_
  decide +kernel

theorem step200202 : Forces 13 101 12 [1,3,0,9,0,5,0,7,0,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step200203 : Forces 13 101 12 [1,3,11,9,0,5,0,7,0,6,8,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step200204 : Forces 13 101 12 [1,3,0,9,11,5,0,7,0,6,8,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step200205 : Forces 13 101 12 [1,3,0,9,0,5,11,7,0,6,8,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step200206 : Forces 13 101 12 [1,3,0,9,0,5,0,7,11,6,8,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step126274 : Forces 13 101 11 [1,3,0,9,0,5,0,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step200202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200203⟩, True.intro⟩, step200204⟩, True.intro⟩, step200205⟩, True.intro⟩, step200206⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69342 : Forces 13 101 10 [1,3,0,9,0,5,0,7,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step126274
  decide +kernel

theorem step69343 : Forces 13 101 10 [1,3,0,0,9,5,0,7,0,6,8,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step69344 : Forces 13 101 10 [1,3,0,0,0,5,9,7,0,6,8,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step69345 : Forces 13 101 10 [1,3,0,0,0,5,0,7,9,6,8,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step32455 : Forces 13 101 9 [1,3,0,0,0,5,0,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step69340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69341⟩, step69342⟩, step69343⟩, True.intro⟩, step69344⟩, True.intro⟩, step69345⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14496 : Forces 13 101 8 [1,3,0,0,0,5,0,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step32449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32450⟩, step32451⟩, step32452⟩, True.intro⟩, step32453⟩, True.intro⟩, step32454⟩, True.intro⟩, step32455⟩, True.intro⟩
  decide +kernel

theorem step32456 : Forces 13 101 9 [1,3,0,0,0,5,0,0,7,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4ca649cc44f2c518828c2),(1,p 0xc98b50c5a49a641cc3cd24418820c2),(1,p 0x64c5a89a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step69346 : Forces 13 101 10 [1,3,8,0,0,5,0,0,7,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e62278a41852082902),(1,p 0x64c5a862d24d320e61e68841842082102),(1,p 0x3262d44d11ce61a2908)] ?_
  decide +kernel

theorem step69347 : Forces 13 101 10 [1,3,8,9,0,5,0,0,7,6,0,2] [] Required := by
  refine priced 10003 [(179,p 0x3262d4316932a9473111ca40c51862883142),(178,p 0x3262d431692aa94730f1ca40c51852882942),(179,p 0xc98b50c5a4aaa49cc3c62902946),(1607,p 0x3262d44d11ce61a2948)] ?_
  decide +kernel

theorem step69348 : Forces 13 101 10 [1,3,8,0,9,5,0,0,7,6,0,2] [] Required := by
  refine priced 9998 [(588,p 0x3262d4316932a94730939478c41862083102),(588,p 0xc96b5113c73982108),(1765,p 0x62d644739c2108)] ?_
  decide +kernel

theorem step69349 : Forces 13 101 10 [1,3,8,0,0,5,9,0,7,6,0,2] [] Required := by
  refine priced 9998 [(185,p 0x3262d4316932520e29062678c41862083102),(1111,p 0x3262d431692a4a0e21061e68841842082102),(926,p 0x62d621081a2108)] ?_
  decide +kernel

theorem step69350 : Forces 13 101 10 [1,3,8,0,0,5,0,9,7,6,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d4316918b41528e62268c41862083102),(2,p 0x3262d44473986922106)] ?_
  decide +kernel

theorem step69351 : Forces 13 101 10 [1,3,8,0,0,5,0,0,7,6,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step32457 : Forces 13 101 9 [1,3,8,0,0,5,0,0,7,6,0,2] [] Required := by
  refine splitGap ?_ step69346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69347⟩, step69348⟩, True.intro⟩, step69349⟩, step69350⟩, True.intro⟩, True.intro⟩, step69351⟩, True.intro⟩
  decide +kernel

theorem step69352 : Forces 13 101 10 [1,3,0,8,0,5,0,0,7,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e62239482c518828c2),(1,p 0x64c5a862d24d320e61e314824418820c2),(1,p 0x3262d44d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step69353 : Forces 13 101 10 [1,3,9,8,0,5,0,0,7,6,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step126275 : Forces 13 101 11 [1,3,0,8,9,5,0,0,7,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c82c518828c2),(1,p 0x19316a18b4934c839839ca24418820c2),(1,p 0x64c5a89a239cc1c318818c2)] ?_
  decide +kernel

theorem step126276 : Forces 13 101 11 [1,3,10,8,9,5,0,0,7,6,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step200207 : Forces 13 101 12 [1,3,0,8,9,5,10,0,7,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step200208 : Forces 13 101 12 [1,3,11,8,9,5,10,0,7,6,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step200209 : Forces 13 101 12 [1,3,0,8,9,5,10,11,7,6,0,2] [] Required := by
  refine collision 4 7 7 10 24 ?_
  decide +kernel

theorem step200210 : Forces 13 101 12 [1,3,0,8,9,5,10,0,7,6,11,2] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step126277 : Forces 13 101 11 [1,3,0,8,9,5,10,0,7,6,0,2] [] Required := by
  refine splitGap ?_ step200207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200208⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200209⟩, True.intro⟩, True.intro⟩, step200210⟩, True.intro⟩
  decide +kernel

theorem step126278 : Forces 13 101 11 [1,3,0,8,9,5,0,10,7,6,0,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step200211 : Forces 13 101 12 [1,3,0,8,9,5,0,0,7,6,10,2] [11] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step200212 : Forces 13 101 12 [1,3,11,8,9,5,0,0,7,6,10,2] [] Required := by
  refine collision 0 4 8 11 23 ?_
  decide +kernel

theorem step200213 : Forces 13 101 12 [1,3,0,8,9,5,11,0,7,6,10,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step200214 : Forces 13 101 12 [1,3,0,8,9,5,0,11,7,6,10,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step126279 : Forces 13 101 11 [1,3,0,8,9,5,0,0,7,6,10,2] [] Required := by
  refine splitGap ?_ step200211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200212⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200213⟩, step200214⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69354 : Forces 13 101 10 [1,3,0,8,9,5,0,0,7,6,0,2] [] Required := by
  refine splitGap ?_ step126275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126276⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126277⟩, step126278⟩, True.intro⟩, True.intro⟩, step126279⟩, True.intro⟩
  decide +kernel

theorem step69355 : Forces 13 101 10 [1,3,0,8,0,5,9,0,7,6,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step69356 : Forces 13 101 10 [1,3,0,8,0,5,0,9,7,6,0,2] [] Required := by
  refine priced 40 [(1,p 0x3262d4316918b41528e622394834618830c2),(1,p 0x3262d4316918b41528e622394834518828c2),(3,p 0x3262d4316918b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step126280 : Forces 13 101 11 [1,3,0,8,0,5,0,0,7,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step126281 : Forces 13 101 11 [1,3,10,8,0,5,0,0,7,6,9,2] [] Required := by
  refine collision 0 4 8 11 22 ?_
  decide +kernel

theorem step126282 : Forces 13 101 11 [1,3,0,8,10,5,0,0,7,6,9,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step126283 : Forces 13 101 11 [1,3,0,8,0,5,10,0,7,6,9,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step126284 : Forces 13 101 11 [1,3,0,8,0,5,0,10,7,6,9,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step69357 : Forces 13 101 10 [1,3,0,8,0,5,0,0,7,6,9,2] [] Required := by
  refine splitGap ?_ step126280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126281⟩, True.intro⟩, step126282⟩, True.intro⟩, step126283⟩, step126284⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32458 : Forces 13 101 9 [1,3,0,8,0,5,0,0,7,6,0,2] [] Required := by
  refine splitGap ?_ step69352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69353⟩, True.intro⟩, step69354⟩, True.intro⟩, step69355⟩, step69356⟩, True.intro⟩, True.intro⟩, step69357⟩, True.intro⟩
  decide +kernel

theorem step32459 : Forces 13 101 9 [1,3,0,0,8,5,0,0,7,6,0,2] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step32460 : Forces 13 101 9 [1,3,0,0,0,5,8,0,7,6,0,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step69358 : Forces 13 101 10 [1,3,0,0,0,5,0,8,7,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc44f2c518828c2),(1,p 0x3262d431692641cc3cd24418820c2),(1,p 0x19316a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step69359 : Forces 13 101 10 [1,3,9,0,0,5,0,8,7,6,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step69360 : Forces 13 101 10 [1,3,0,9,0,5,0,8,7,6,0,2] [] Required := by
  refine priced 40 [(1,p 0x3262d4316918b41528e622394834618830c2),(1,p 0x3262d4316918b41528e622394834518828c2),(3,p 0x3262d4316918b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step126285 : Forces 13 101 11 [1,3,0,0,9,5,0,8,7,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e610728f2c518828c2),(1,p 0x19316a18b49320e60e728d24418820c2),(1,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step126286 : Forces 13 101 11 [1,3,10,0,9,5,0,8,7,6,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step126287 : Forces 13 101 11 [1,3,0,10,9,5,0,8,7,6,0,2] [] Required := by
  refine priced 10002 [(417,p 0x19316a18b48c5a0a94730939439c834618830c2),(833,p 0xc98b50c5a462d04c839839ca24418820c2)] ?_
  decide +kernel

theorem step126288 : Forces 13 101 11 [1,3,0,0,9,5,10,8,7,6,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step126289 : Forces 13 101 11 [1,3,0,0,9,5,0,8,7,6,10,2] [] Required := by
  refine priced 3 [(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step69361 : Forces 13 101 10 [1,3,0,0,9,5,0,8,7,6,0,2] [] Required := by
  refine splitGap ?_ step126285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126286⟩, step126287⟩, True.intro⟩, True.intro⟩, step126288⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126289⟩, True.intro⟩
  decide +kernel

theorem step69362 : Forces 13 101 10 [1,3,0,0,0,5,9,8,7,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step69363 : Forces 13 101 10 [1,3,0,0,0,5,0,8,7,6,9,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step32461 : Forces 13 101 9 [1,3,0,0,0,5,0,8,7,6,0,2] [] Required := by
  refine splitGap ?_ step69358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69359⟩, step69360⟩, step69361⟩, True.intro⟩, step69362⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69363⟩, True.intro⟩
  decide +kernel

theorem step32462 : Forces 13 101 9 [1,3,0,0,0,5,0,0,7,6,8,2] [] Required := by
  refine priced 10 [(1,p 0xaa641cc3cd24418820c2),(1,p 0xaa239cc3cd24318818c2)] ?_
  decide +kernel

theorem step14497 : Forces 13 101 8 [1,3,0,0,0,5,0,0,7,6,0,2] [] Required := by
  refine splitGap ?_ step32456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32457⟩, step32458⟩, step32459⟩, True.intro⟩, step32460⟩, step32461⟩, True.intro⟩, True.intro⟩, step32462⟩, True.intro⟩
  decide +kernel

theorem step32463 : Forces 13 101 9 [1,3,0,0,0,5,0,0,0,6,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f2c518828c2),(1,p 0x329a641cc3cd24418820c2),(1,p 0x269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step32464 : Forces 13 101 9 [1,3,8,0,0,5,0,0,0,6,7,2] [] Required := by
  refine priced 1 [(1,p 0x4d11ce7162108)] ?_
  decide +kernel

theorem step126290 : Forces 13 101 11 [1,3,0,8,0,5,0,0,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step126291 : Forces 13 101 11 [1,3,10,8,0,5,0,0,0,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step126292 : Forces 13 101 11 [1,3,0,8,10,5,0,0,0,6,7,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step126293 : Forces 13 101 11 [1,3,0,8,0,5,10,0,0,6,7,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step200215 : Forces 13 101 12 [1,3,0,8,0,5,0,10,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step200216 : Forces 13 101 12 [1,3,11,8,0,5,0,10,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step290378 : Forces 13 101 13 [1,3,0,8,11,5,0,10,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step290379 : Forces 13 101 13 [1,3,12,8,11,5,0,10,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step414431 : Forces 13 101 15 [1,3,0,8,11,5,12,10,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step414432 : Forces 13 101 15 [1,3,14,8,11,5,12,10,0,6,7,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step414433 : Forces 13 101 15 [1,3,0,8,11,5,12,10,14,6,7,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step369613 : Forces 13 101 14 [1,3,0,8,11,5,12,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step414431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414432⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414433⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290380 : Forces 13 101 13 [1,3,0,8,11,5,12,10,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step369613
  decide +kernel

theorem step414434 : Forces 13 101 15 [1,3,0,8,11,5,0,10,12,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step414435 : Forces 13 101 15 [1,3,14,8,11,5,0,10,12,6,7,2] [] Required := by
  refine collision 1 4 8 11 25 ?_
  decide +kernel

theorem step414436 : Forces 13 101 15 [1,3,0,8,11,5,14,10,12,6,7,2] [] Required := by
  refine collision 3 6 6 8 24 ?_
  decide +kernel

theorem step369614 : Forces 13 101 14 [1,3,0,8,11,5,0,10,12,6,7,2] [] Required := by
  refine splitGap ?_ step414434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414435⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414436⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290381 : Forces 13 101 13 [1,3,0,8,11,5,0,10,12,6,7,2] [] Required := by
  refine advance 9 11 ?_ step369614
  decide +kernel

theorem step200217 : Forces 13 101 12 [1,3,0,8,11,5,0,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step290378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290379⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290380⟩, True.intro⟩, step290381⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290382 : Forces 13 101 13 [1,3,0,8,0,5,11,10,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step290383 : Forces 13 101 13 [1,3,12,8,0,5,11,10,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step414437 : Forces 13 101 15 [1,3,0,8,12,5,11,10,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step414438 : Forces 13 101 15 [1,3,14,8,12,5,11,10,0,6,7,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step414439 : Forces 13 101 15 [1,3,0,8,12,5,11,10,14,6,7,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step369615 : Forces 13 101 14 [1,3,0,8,12,5,11,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step414437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414438⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414439⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290384 : Forces 13 101 13 [1,3,0,8,12,5,11,10,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step369615
  decide +kernel

theorem step414440 : Forces 13 101 15 [1,3,0,8,0,5,11,10,12,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step414441 : Forces 13 101 15 [1,3,14,8,0,5,11,10,12,6,7,2] [] Required := by
  refine collision 1 4 8 11 25 ?_
  decide +kernel

theorem step414442 : Forces 13 101 15 [1,3,0,8,14,5,11,10,12,6,7,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step369616 : Forces 13 101 14 [1,3,0,8,0,5,11,10,12,6,7,2] [] Required := by
  refine splitGap ?_ step414440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414441⟩, True.intro⟩, step414442⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290385 : Forces 13 101 13 [1,3,0,8,0,5,11,10,12,6,7,2] [] Required := by
  refine advance 9 11 ?_ step369616
  decide +kernel

theorem step200218 : Forces 13 101 12 [1,3,0,8,0,5,11,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step290382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290383⟩, True.intro⟩, step290384⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290385⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290386 : Forces 13 101 13 [1,3,0,8,0,5,0,10,11,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step290387 : Forces 13 101 13 [1,3,12,8,0,5,0,10,11,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step290388 : Forces 13 101 13 [1,3,0,8,12,5,0,10,11,6,7,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step290389 : Forces 13 101 13 [1,3,0,8,0,5,12,10,11,6,7,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step200219 : Forces 13 101 12 [1,3,0,8,0,5,0,10,11,6,7,2] [] Required := by
  refine splitGap ?_ step290386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290387⟩, True.intro⟩, step290388⟩, True.intro⟩, step290389⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126294 : Forces 13 101 11 [1,3,0,8,0,5,0,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step200215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200216⟩, True.intro⟩, step200217⟩, True.intro⟩, step200218⟩, True.intro⟩, step200219⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200220 : Forces 13 101 12 [1,3,0,8,0,5,0,0,10,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step200221 : Forces 13 101 12 [1,3,11,8,0,5,0,0,10,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step200222 : Forces 13 101 12 [1,3,0,8,11,5,0,0,10,6,7,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step200223 : Forces 13 101 12 [1,3,0,8,0,5,11,0,10,6,7,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step290390 : Forces 13 101 13 [1,3,0,8,0,5,0,11,10,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step290391 : Forces 13 101 13 [1,3,12,8,0,5,0,11,10,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step290392 : Forces 13 101 13 [1,3,0,8,12,5,0,11,10,6,7,2] [] Required := by
  refine collision 3 6 8 12 25 ?_
  decide +kernel

theorem step290393 : Forces 13 101 13 [1,3,0,8,0,5,12,11,10,6,7,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step200224 : Forces 13 101 12 [1,3,0,8,0,5,0,11,10,6,7,2] [] Required := by
  refine splitGap ?_ step290390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290391⟩, True.intro⟩, step290392⟩, True.intro⟩, step290393⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126295 : Forces 13 101 11 [1,3,0,8,0,5,0,0,10,6,7,2] [] Required := by
  refine splitGap ?_ step200220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200221⟩, True.intro⟩, step200222⟩, True.intro⟩, step200223⟩, step200224⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69364 : Forces 13 101 10 [1,3,0,8,0,5,0,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step126290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126291⟩, True.intro⟩, step126292⟩, True.intro⟩, step126293⟩, step126294⟩, step126295⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32465 : Forces 13 101 9 [1,3,0,8,0,5,0,0,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step69364
  decide +kernel

theorem step32466 : Forces 13 101 9 [1,3,0,0,8,5,0,0,0,6,7,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step32467 : Forces 13 101 9 [1,3,0,0,0,5,8,0,0,6,7,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step126296 : Forces 13 101 11 [1,3,0,0,0,5,0,8,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step126297 : Forces 13 101 11 [1,3,10,0,0,5,0,8,0,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step200225 : Forces 13 101 12 [1,3,0,10,0,5,0,8,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step200226 : Forces 13 101 12 [1,3,11,10,0,5,0,8,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step290394 : Forces 13 101 13 [1,3,0,10,11,5,0,8,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step290395 : Forces 13 101 13 [1,3,12,10,11,5,0,8,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step414443 : Forces 13 101 15 [1,3,0,10,11,5,12,8,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step414444 : Forces 13 101 15 [1,3,14,10,11,5,12,8,0,6,7,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step414445 : Forces 13 101 15 [1,3,0,10,11,5,12,8,14,6,7,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step369617 : Forces 13 101 14 [1,3,0,10,11,5,12,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step414443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414444⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414445⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290396 : Forces 13 101 13 [1,3,0,10,11,5,12,8,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step369617
  decide +kernel

theorem step290397 : Forces 13 101 13 [1,3,0,10,11,5,0,8,12,6,7,2] [] Required := by
  refine collision 3 6 7 10 26 ?_
  decide +kernel

theorem step200227 : Forces 13 101 12 [1,3,0,10,11,5,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step290394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290395⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290396⟩, True.intro⟩, step290397⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290398 : Forces 13 101 13 [1,3,0,10,0,5,11,8,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step290399 : Forces 13 101 13 [1,3,12,10,0,5,11,8,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step414446 : Forces 13 101 15 [1,3,0,10,12,5,11,8,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step414447 : Forces 13 101 15 [1,3,14,10,12,5,11,8,0,6,7,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step414448 : Forces 13 101 15 [1,3,0,10,12,5,11,8,14,6,7,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step369618 : Forces 13 101 14 [1,3,0,10,12,5,11,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step414446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414447⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414448⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290400 : Forces 13 101 13 [1,3,0,10,12,5,11,8,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step369618
  decide +kernel

theorem step290401 : Forces 13 101 13 [1,3,0,10,0,5,11,8,12,6,7,2] [] Required := by
  refine priced 10 [(1,p 0x1e314824418820c2),(1,p 0x1e314824318818c2)] ?_
  decide +kernel

theorem step200228 : Forces 13 101 12 [1,3,0,10,0,5,11,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step290398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290399⟩, True.intro⟩, step290400⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290401⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200229 : Forces 13 101 12 [1,3,0,10,0,5,0,8,11,6,7,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step126298 : Forces 13 101 11 [1,3,0,10,0,5,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step200225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200226⟩, True.intro⟩, step200227⟩, True.intro⟩, step200228⟩, True.intro⟩, step200229⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126299 : Forces 13 101 11 [1,3,0,0,10,5,0,8,0,6,7,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step126300 : Forces 13 101 11 [1,3,0,0,0,5,10,8,0,6,7,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step126301 : Forces 13 101 11 [1,3,0,0,0,5,0,8,10,6,7,2] [] Required := by
  refine priced 3 [(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step69365 : Forces 13 101 10 [1,3,0,0,0,5,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step126296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126297⟩, step126298⟩, step126299⟩, True.intro⟩, step126300⟩, True.intro⟩, step126301⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32468 : Forces 13 101 9 [1,3,0,0,0,5,0,8,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step69365
  decide +kernel

theorem step32469 : Forces 13 101 9 [1,3,0,0,0,5,0,0,8,6,7,2] [] Required := by
  refine priced 10000 [(3333,p 0x9a239cc34b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step14498 : Forces 13 101 8 [1,3,0,0,0,5,0,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step32463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32464⟩, step32465⟩, step32466⟩, True.intro⟩, step32467⟩, step32468⟩, step32469⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14499 : Forces 13 101 8 [1,3,0,0,0,5,0,0,0,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f2c518828c2),(1,p 0xcb29a641cc3cd24418820c2),(1,p 0xca69a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step14500 : Forces 13 101 8 [1,3,7,0,0,5,0,0,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x154d11ce7162108)] ?_
  decide +kernel

end Pure13L101
