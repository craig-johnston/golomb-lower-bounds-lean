import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step63542 : Forces 13 101 10 [1,4,0,0,7,3,0,0,0,0,2,6] [9] Required := by
  refine priced 18 [(1,p 0x65965324e610728f2c518828c2),(1,p 0x6594d320e60e728d24418820c2),(1,p 0x329a688e730b1c318818c2)] ?_
  decide +kernel

theorem step63543 : Forces 13 101 10 [1,4,9,0,7,3,0,0,0,0,2,6] [] Required := by
  refine priced 9999 [(714,p 0x32cb2992730939478c41862083102),(715,p 0x194d13c73982108),(1428,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step63544 : Forces 13 101 10 [1,4,0,9,7,3,0,0,0,0,2,6] [] Required := by
  refine priced 40 [(3,p 0x32cb2992730839441c834618830c2),(1,p 0x195d344739839ca24318818c2),(3,p 0xba689e39cc),(1,p 0xba64210)] ?_
  decide +kernel

theorem step63545 : Forces 13 101 10 [1,4,0,0,7,3,9,0,0,0,2,6] [] Required := by
  refine priced 10005 [(455,p 0x32cb25a0e25061282913c618830c2),(454,p 0xcae990838d1c318818c2),(455,p 0xca6990838b1c318818c2),(454,p 0xca6890838b1c318818c2)] ?_
  decide +kernel

theorem step187144 : Forces 13 101 12 [1,4,0,0,7,3,0,9,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step187145 : Forces 13 101 12 [1,4,11,0,7,3,0,9,0,0,2,6] [] Required := by
  refine priced 9998 [(588,p 0x1964c4a0992730839478c41862083102),(2353,p 0x2e4a523c73982108)] ?_
  decide +kernel

theorem step187146 : Forces 13 101 12 [1,4,0,11,7,3,0,9,0,0,2,6] [] Required := by
  refine priced 9999 [(556,p 0x1964c4a0a92730939441c834618830c2),(277,p 0x1964b4a0990730839439c834618830c2),(1111,p 0x5c94a439ce)] ?_
  decide +kernel

theorem step187147 : Forces 13 101 12 [1,4,0,0,7,3,11,9,0,0,2,6] [] Required := by
  refine priced 10006 [(385,p 0x1964c4a0624e312616929344818838c2),(1153,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step275336 : Forces 13 101 13 [1,4,0,0,7,3,0,9,11,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step275337 : Forces 13 101 13 [1,4,12,0,7,3,0,9,11,0,2,6] [] Required := by
  refine priced 16 [(1,p 0xc98a48c520992730939478c41862083102),(3,p 0x5a943c73982108)] ?_
  decide +kernel

theorem step275338 : Forces 13 101 13 [1,4,0,12,7,3,0,9,11,0,2,6] [] Required := by
  refine priced 9997 [(500,p 0xc98a48c520b94730939441c834618830c2),(333,p 0xc98a48c520992730839439c834618830c2)] ?_
  decide +kernel

theorem step275339 : Forces 13 101 13 [1,4,0,0,7,3,12,9,11,0,2,6] [] Required := by
  refine priced 9999 [(476,p 0x326292314814a39134618830c2),(476,p 0xc96a48d1c318818c2),(953,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step275340 : Forces 13 101 13 [1,4,0,0,7,3,0,9,11,12,2,6] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step187148 : Forces 13 101 12 [1,4,0,0,7,3,0,9,11,0,2,6] [] Required := by
  refine splitGap ?_ step275336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275337⟩, step275338⟩, True.intro⟩, True.intro⟩, step275339⟩, True.intro⟩, True.intro⟩, step275340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275341 : Forces 13 101 13 [1,4,0,0,7,3,0,9,0,11,2,6] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step275342 : Forces 13 101 13 [1,4,12,0,7,3,0,9,0,11,2,6] [] Required := by
  refine priced 9998 [(588,p 0x64c4a0992730839478c41862083102),(2353,p 0x4a523c73982108)] ?_
  decide +kernel

theorem step275343 : Forces 13 101 13 [1,4,0,12,7,3,0,9,0,11,2,6] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step275344 : Forces 13 101 13 [1,4,0,0,7,3,12,9,0,11,2,6] [] Required := by
  refine priced 10000 [(3333,p 0x992940b1c318818c2),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step409988 : Forces 13 101 15 [1,4,0,0,7,3,0,9,12,11,2,6] [14] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step409989 : Forces 13 101 15 [1,4,14,0,7,3,0,9,12,11,2,6] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step409990 : Forces 13 101 15 [1,4,0,14,7,3,0,9,12,11,2,6] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step409991 : Forces 13 101 15 [1,4,0,0,7,3,14,9,12,11,2,6] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step361148 : Forces 13 101 14 [1,4,0,0,7,3,0,9,12,11,2,6] [] Required := by
  refine splitGap ?_ step409988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409989⟩, step409990⟩, True.intro⟩, True.intro⟩, step409991⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275345 : Forces 13 101 13 [1,4,0,0,7,3,0,9,12,11,2,6] [] Required := by
  refine advance 9 11 ?_ step361148
  decide +kernel

theorem step187149 : Forces 13 101 12 [1,4,0,0,7,3,0,9,0,11,2,6] [] Required := by
  refine splitGap ?_ step275341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275342⟩, step275343⟩, True.intro⟩, True.intro⟩, step275344⟩, True.intro⟩, step275345⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117336 : Forces 13 101 11 [1,4,0,0,7,3,0,9,0,0,2,6] [] Required := by
  refine splitGap ?_ step187144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187145⟩, step187146⟩, True.intro⟩, True.intro⟩, step187147⟩, True.intro⟩, step187148⟩, step187149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63546 : Forces 13 101 10 [1,4,0,0,7,3,0,9,0,0,2,6] [] Required := by
  refine advance 4 6 ?_ step117336
  decide +kernel

theorem step187150 : Forces 13 101 12 [1,4,0,0,7,3,0,0,9,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step187151 : Forces 13 101 12 [1,4,11,0,7,3,0,0,9,0,2,6] [] Required := by
  refine priced 16 [(1,p 0x19314932992730939478c41862083102),(3,p 0x16a5113c73982108),(1,p 0xa5284210)] ?_
  decide +kernel

theorem step187152 : Forces 13 101 12 [1,4,0,11,7,3,0,0,9,0,2,6] [] Required := by
  refine priced 33 [(2,p 0x19314932992730839439c834618830c2),(3,p 0xc96a49344839839ca1c318818c2)] ?_
  decide +kernel

theorem step187153 : Forces 13 101 12 [1,4,0,0,7,3,11,0,9,0,2,6] [] Required := by
  refine priced 9999 [(533,p 0x193149324a0e250612828f34618830c2),(934,p 0xc96a493210710830d1c318818c2),(266,p 0x2d4a1084091c318818c2)] ?_
  decide +kernel

theorem step275346 : Forces 13 101 13 [1,4,0,0,7,3,0,11,9,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step275347 : Forces 13 101 13 [1,4,12,0,7,3,0,11,9,0,2,6] [] Required := by
  refine priced 16 [(1,p 0xc98a48c520992730939478c41862083102),(3,p 0x5a943c73982108)] ?_
  decide +kernel

theorem step275348 : Forces 13 101 13 [1,4,0,12,7,3,0,11,9,0,2,6] [] Required := by
  refine priced 9997 [(500,p 0xc98a48c520b94730939441c834618830c2),(333,p 0xc98a48c520992730839439c834618830c2)] ?_
  decide +kernel

theorem step275349 : Forces 13 101 13 [1,4,0,0,7,3,12,11,9,0,2,6] [] Required := by
  refine priced 9999 [(526,p 0x19314918a40f34618830c2),(1053,p 0xc96a48d1c318818c2)] ?_
  decide +kernel

theorem step275350 : Forces 13 101 13 [1,4,0,0,7,3,0,11,9,12,2,6] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step187154 : Forces 13 101 12 [1,4,0,0,7,3,0,11,9,0,2,6] [] Required := by
  refine splitGap ?_ step275346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275347⟩, step275348⟩, True.intro⟩, True.intro⟩, step275349⟩, True.intro⟩, True.intro⟩, step275350⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187155 : Forces 13 101 12 [1,4,0,0,7,3,0,0,9,11,2,6] [] Required := by
  refine priced 16 [(1,p 0x65324e610728f34518828c2),(1,p 0x4d11ce60e728d1c318818c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step117337 : Forces 13 101 11 [1,4,0,0,7,3,0,0,9,0,2,6] [] Required := by
  refine splitGap ?_ step187150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187151⟩, step187152⟩, True.intro⟩, True.intro⟩, step187153⟩, step187154⟩, True.intro⟩, step187155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63547 : Forces 13 101 10 [1,4,0,0,7,3,0,0,9,0,2,6] [] Required := by
  refine advance 4 6 ?_ step117337
  decide +kernel

theorem step63548 : Forces 13 101 10 [1,4,0,0,7,3,0,0,0,9,2,6] [] Required := by
  refine priced 10001 [(1667,p 0x174d11ce60e728d1c318818c2),(1666,p 0x2688e738b1c318818c2),(1667,p 0x1344739c2108)] ?_
  decide +kernel

theorem step29886 : Forces 13 101 9 [1,4,0,0,7,3,0,0,0,0,2,6] [] Required := by
  refine splitGap ?_ step63542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63543⟩, step63544⟩, True.intro⟩, True.intro⟩, step63545⟩, step63546⟩, step63547⟩, step63548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13748 : Forces 13 101 8 [1,4,0,0,7,3,0,0,0,0,2,6] [] Required := by
  refine advance 10 12 ?_ step29886
  decide +kernel

theorem step13749 : Forces 13 101 8 [1,4,0,0,0,3,7,0,0,0,2,6] [] Required := by
  refine priced 16 [(1,p 0x6594c941c4a0c44d24418820c2),(1,p 0x6574c941c420c3cd24418820c2),(1,p 0x6574c841c420c3cd24318818c2)] ?_
  decide +kernel

theorem step63549 : Forces 13 101 10 [1,4,0,0,0,3,0,7,0,0,2,6] [9] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step117338 : Forces 13 101 11 [1,4,9,0,0,3,0,7,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step117339 : Forces 13 101 11 [1,4,9,10,0,3,0,7,0,0,2,6] [] Required := by
  refine priced 8 [(1,p 0x32b92941120e61a3148),(1,p 0x32992941120e61a3148)] ?_
  decide +kernel

theorem step117340 : Forces 13 101 11 [1,4,9,0,10,3,0,7,0,0,2,6] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step117341 : Forces 13 101 11 [1,4,9,0,0,3,10,7,0,0,2,6] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step187156 : Forces 13 101 12 [1,4,9,0,0,3,0,7,10,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step187157 : Forces 13 101 12 [1,4,9,11,0,3,0,7,10,0,2,6] [] Required := by
  refine priced 10001 [(345,p 0xc98a48c52099273111ca40c51862883142),(1379,p 0xc96a49320e61a3148)] ?_
  decide +kernel

theorem step187158 : Forces 13 101 12 [1,4,9,0,11,3,0,7,10,0,2,6] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step187159 : Forces 13 101 12 [1,4,9,0,0,3,11,7,10,0,2,6] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step187160 : Forces 13 101 12 [1,4,9,0,0,3,0,7,10,11,2,6] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step117342 : Forces 13 101 11 [1,4,9,0,0,3,0,7,10,0,2,6] [] Required := by
  refine splitGap ?_ step187156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187157⟩, step187158⟩, True.intro⟩, step187159⟩, True.intro⟩, True.intro⟩, step187160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117343 : Forces 13 101 11 [1,4,9,0,0,3,0,7,0,10,2,6] [] Required := by
  refine priced 10 [(1,p 0xb92941120e61a68841842082102),(1,p 0x2e4a504473986922106),(2,p 0x4a521ce71a2108)] ?_
  decide +kernel

theorem step63550 : Forces 13 101 10 [1,4,9,0,0,3,0,7,0,0,2,6] [] Required := by
  refine splitGap ?_ step117338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step117339⟩, step117340⟩, True.intro⟩, step117341⟩, True.intro⟩, step117342⟩, step117343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117344 : Forces 13 101 11 [1,4,0,9,0,3,0,7,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step117345 : Forces 13 101 11 [1,4,10,9,0,3,0,7,0,0,2,6] [] Required := by
  refine priced 8 [(1,p 0x32b92941120e61a3148),(1,p 0x32992941120e61a3148)] ?_
  decide +kernel

theorem step117346 : Forces 13 101 11 [1,4,0,9,10,3,0,7,0,0,2,6] [] Required := by
  refine priced 9997 [(208,p 0x1964c4a0b92730939441c834618830c2),(625,p 0x1964c4a0992730839441c834618830c2),(1042,p 0x5c94a439ce)] ?_
  decide +kernel

theorem step187161 : Forces 13 101 12 [1,4,0,9,0,3,10,7,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step187162 : Forces 13 101 12 [1,4,11,9,0,3,10,7,0,0,2,6] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step187163 : Forces 13 101 12 [1,4,0,9,11,3,10,7,0,0,2,6] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step187164 : Forces 13 101 12 [1,4,0,9,0,3,10,7,11,0,2,6] [] Required := by
  refine priced 13 [(1,p 0x3262922d482239482c418820c2),(1,p 0x192d491e314824418820c2)] ?_
  decide +kernel

theorem step187165 : Forces 13 101 12 [1,4,0,9,0,3,10,7,0,11,2,6] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step117347 : Forces 13 101 11 [1,4,0,9,0,3,10,7,0,0,2,6] [] Required := by
  refine splitGap ?_ step187161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187162⟩, True.intro⟩, step187163⟩, True.intro⟩, True.intro⟩, True.intro⟩, step187164⟩, step187165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187166 : Forces 13 101 12 [1,4,0,9,0,3,0,7,10,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step187167 : Forces 13 101 12 [1,4,11,9,0,3,0,7,10,0,2,6] [] Required := by
  refine priced 10001 [(345,p 0xc98a48c52099273111ca40c51862883142),(1379,p 0xc96a49320e61a3148)] ?_
  decide +kernel

theorem step187168 : Forces 13 101 12 [1,4,0,9,11,3,0,7,10,0,2,6] [] Required := by
  refine priced 9997 [(625,p 0xc98a48c520b92730939441c834618830c2),(208,p 0xc98a48c520992730839439c834618830c2),(1250,p 0x5294)] ?_
  decide +kernel

theorem step187169 : Forces 13 101 12 [1,4,0,9,0,3,11,7,10,0,2,6] [] Required := by
  refine priced 13 [(1,p 0x3262922d482239482c418820c2),(1,p 0x192d491e314824418820c2)] ?_
  decide +kernel

theorem step187170 : Forces 13 101 12 [1,4,0,9,0,3,0,7,10,11,2,6] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step117348 : Forces 13 101 11 [1,4,0,9,0,3,0,7,10,0,2,6] [] Required := by
  refine splitGap ?_ step187166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187167⟩, True.intro⟩, step187168⟩, True.intro⟩, step187169⟩, True.intro⟩, True.intro⟩, step187170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187171 : Forces 13 101 12 [1,4,0,9,0,3,0,7,0,10,2,6] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step187172 : Forces 13 101 12 [1,4,11,9,0,3,0,7,0,10,2,6] [] Required := by
  refine priced 10000 [(769,p 0xc96941120e61a3148),(2308,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step361149 : Forces 13 101 14 [1,4,0,9,11,3,0,7,0,10,2,6] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step361150 : Forces 13 101 14 [1,4,13,9,11,3,0,7,0,10,2,6] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step361151 : Forces 13 101 14 [1,4,0,9,11,3,13,7,0,10,2,6] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step361152 : Forces 13 101 14 [1,4,0,9,11,3,0,7,13,10,2,6] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step275351 : Forces 13 101 13 [1,4,0,9,11,3,0,7,0,10,2,6] [] Required := by
  refine splitGap ?_ step361149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361150⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361151⟩, True.intro⟩, step361152⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187173 : Forces 13 101 12 [1,4,0,9,11,3,0,7,0,10,2,6] [] Required := by
  refine advance 9 11 ?_ step275351
  decide +kernel

theorem step187174 : Forces 13 101 12 [1,4,0,9,0,3,11,7,0,10,2,6] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step187175 : Forces 13 101 12 [1,4,0,9,0,3,0,7,11,10,2,6] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step117349 : Forces 13 101 11 [1,4,0,9,0,3,0,7,0,10,2,6] [] Required := by
  refine splitGap ?_ step187171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187172⟩, True.intro⟩, step187173⟩, True.intro⟩, step187174⟩, True.intro⟩, step187175⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63551 : Forces 13 101 10 [1,4,0,9,0,3,0,7,0,0,2,6] [] Required := by
  refine splitGap ?_ step117344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117345⟩, True.intro⟩, step117346⟩, True.intro⟩, step117347⟩, True.intro⟩, step117348⟩, step117349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117350 : Forces 13 101 11 [1,4,0,0,9,3,0,7,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step117351 : Forces 13 101 11 [1,4,10,0,9,3,0,7,0,0,2,6] [] Required := by
  refine priced 10004 [(345,p 0x1964c4a0992730939478c41862083102),(345,p 0x1964c4a0992730839468c41862083102),(1034,p 0xca64a504473982108),(345,p 0xba64a503c73982108)] ?_
  decide +kernel

theorem step117352 : Forces 13 101 11 [1,4,0,10,9,3,0,7,0,0,2,6] [] Required := by
  refine priced 9997 [(208,p 0x1964c4a0b92730939441c834618830c2),(625,p 0x1964c4a0992730839441c834618830c2),(1042,p 0x5c94a439ce)] ?_
  decide +kernel

theorem step117353 : Forces 13 101 11 [1,4,0,0,9,3,10,7,0,0,2,6] [] Required := by
  refine priced 9997 [(120,p 0x1964c4a05a4e25261292913c618830c2),(362,p 0x1964c4a05a4e252612929134518828c2),(120,p 0x1964c4a04a4e252612929134518828c2),(1205,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step187176 : Forces 13 101 12 [1,4,0,0,9,3,0,7,10,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step187177 : Forces 13 101 12 [1,4,11,0,9,3,0,7,10,0,2,6] [] Required := by
  refine priced 16 [(1,p 0xc98a48c520992730939478c41862083102),(3,p 0x5a943c73982108),(1,p 0x5294)] ?_
  decide +kernel

theorem step187178 : Forces 13 101 12 [1,4,0,11,9,3,0,7,10,0,2,6] [] Required := by
  refine priced 9997 [(625,p 0xc98a48c520b92730939441c834618830c2),(208,p 0xc98a48c520992730839439c834618830c2),(1250,p 0x5294)] ?_
  decide +kernel

theorem step187179 : Forces 13 101 12 [1,4,0,0,9,3,11,7,10,0,2,6] [] Required := by
  refine priced 10006 [(385,p 0xc98a48c520628e314616a29344818838c2),(1153,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step187180 : Forces 13 101 12 [1,4,0,0,9,3,0,7,10,11,2,6] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step117354 : Forces 13 101 11 [1,4,0,0,9,3,0,7,10,0,2,6] [] Required := by
  refine splitGap ?_ step187176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187177⟩, step187178⟩, True.intro⟩, True.intro⟩, step187179⟩, True.intro⟩, True.intro⟩, step187180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117355 : Forces 13 101 11 [1,4,0,0,9,3,0,7,0,10,2,6] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step63552 : Forces 13 101 10 [1,4,0,0,9,3,0,7,0,0,2,6] [] Required := by
  refine splitGap ?_ step117350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117351⟩, step117352⟩, True.intro⟩, True.intro⟩, step117353⟩, True.intro⟩, step117354⟩, step117355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117356 : Forces 13 101 11 [1,4,0,0,0,3,9,7,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step117357 : Forces 13 101 11 [1,4,10,0,0,3,9,7,0,0,2,6] [] Required := by
  refine priced 10001 [(833,p 0xcae4a5025271e58841842082102),(834,p 0xca64a5025271e58841842082102),(1666,p 0x5d325281a2108)] ?_
  decide +kernel

theorem step187181 : Forces 13 101 12 [1,4,0,10,0,3,9,7,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step187182 : Forces 13 101 12 [1,4,11,10,0,3,9,7,0,0,2,6] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step187183 : Forces 13 101 12 [1,4,0,10,11,3,9,7,0,0,2,6] [] Required := by
  refine priced 10006 [(385,p 0xcb26250312718930b4944a4844818838c2),(1153,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step187184 : Forces 13 101 12 [1,4,0,10,0,3,9,7,11,0,2,6] [] Required := by
  refine priced 13 [(1,p 0x3262922d482239482c418820c2),(1,p 0x192d491e314824418820c2)] ?_
  decide +kernel

theorem step187185 : Forces 13 101 12 [1,4,0,10,0,3,9,7,0,11,2,6] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step117358 : Forces 13 101 11 [1,4,0,10,0,3,9,7,0,0,2,6] [] Required := by
  refine splitGap ?_ step187181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187182⟩, True.intro⟩, step187183⟩, True.intro⟩, True.intro⟩, True.intro⟩, step187184⟩, step187185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117359 : Forces 13 101 11 [1,4,0,0,10,3,9,7,0,0,2,6] [] Required := by
  refine priced 9997 [(120,p 0x1964c4a05a4e25261292913c618830c2),(362,p 0x1964c4a05a4e252612929134518828c2),(120,p 0x1964c4a04a4e252612929134518828c2),(1205,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step117360 : Forces 13 101 11 [1,4,0,0,0,3,9,7,10,0,2,6] [] Required := by
  refine priced 10003 [(182,p 0xc98a48c5205a8e4d134618830c2),(1000,p 0x64c5245a9044d2c418820c2),(273,p 0x2c91c318818c2)] ?_
  decide +kernel

theorem step117361 : Forces 13 101 11 [1,4,0,0,0,3,9,7,0,10,2,6] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step63553 : Forces 13 101 10 [1,4,0,0,0,3,9,7,0,0,2,6] [] Required := by
  refine splitGap ?_ step117356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117357⟩, step117358⟩, step117359⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117360⟩, step117361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117362 : Forces 13 101 11 [1,4,0,0,0,3,0,7,9,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step187186 : Forces 13 101 12 [1,4,10,0,0,3,0,7,9,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step275352 : Forces 13 101 13 [1,4,10,11,0,3,0,7,9,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step275353 : Forces 13 101 13 [1,4,10,11,12,3,0,7,9,0,2,6] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step275354 : Forces 13 101 13 [1,4,10,11,0,3,12,7,9,0,2,6] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step275355 : Forces 13 101 13 [1,4,10,11,0,3,0,7,9,12,2,6] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step187187 : Forces 13 101 12 [1,4,10,11,0,3,0,7,9,0,2,6] [] Required := by
  refine splitGap ?_ step275352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275353⟩, True.intro⟩, step275354⟩, True.intro⟩, True.intro⟩, step275355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187188 : Forces 13 101 12 [1,4,10,0,11,3,0,7,9,0,2,6] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step187189 : Forces 13 101 12 [1,4,10,0,0,3,11,7,9,0,2,6] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step187190 : Forces 13 101 12 [1,4,10,0,0,3,0,7,9,11,2,6] [] Required := by
  refine priced 18 [(1,p 0x1324e62278a41852082902),(1,p 0x1320e61e68841842082102),(1,p 0x111ce61a2908)] ?_
  decide +kernel

theorem step117363 : Forces 13 101 11 [1,4,10,0,0,3,0,7,9,0,2,6] [] Required := by
  refine splitGap ?_ step187186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187187⟩, step187188⟩, True.intro⟩, step187189⟩, True.intro⟩, True.intro⟩, step187190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187191 : Forces 13 101 12 [1,4,0,10,0,3,0,7,9,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step187192 : Forces 13 101 12 [1,4,11,10,0,3,0,7,9,0,2,6] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step187193 : Forces 13 101 12 [1,4,0,10,11,3,0,7,9,0,2,6] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730839439c834518828c2),(370,p 0xc98a48c520992730839439c82c418820c2)] ?_
  decide +kernel

theorem step187194 : Forces 13 101 12 [1,4,0,10,0,3,11,7,9,0,2,6] [] Required := by
  refine priced 13 [(1,p 0x3262922d482239482c418820c2),(1,p 0x192d491e314824418820c2)] ?_
  decide +kernel

theorem step187195 : Forces 13 101 12 [1,4,0,10,0,3,0,7,9,11,2,6] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step117364 : Forces 13 101 11 [1,4,0,10,0,3,0,7,9,0,2,6] [] Required := by
  refine splitGap ?_ step187191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187192⟩, True.intro⟩, step187193⟩, True.intro⟩, step187194⟩, True.intro⟩, True.intro⟩, step187195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187196 : Forces 13 101 12 [1,4,0,0,10,3,0,7,9,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step187197 : Forces 13 101 12 [1,4,11,0,10,3,0,7,9,0,2,6] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step187198 : Forces 13 101 12 [1,4,0,11,10,3,0,7,9,0,2,6] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730839439c834518828c2),(370,p 0xc98a48c520992730839439c82c418820c2)] ?_
  decide +kernel

theorem step187199 : Forces 13 101 12 [1,4,0,0,10,3,11,7,9,0,2,6] [] Required := by
  refine priced 9998 [(345,p 0x326292314816a39134618830c2),(689,p 0x19314916a40d2c418820c2),(345,p 0x16a5091c318818c2)] ?_
  decide +kernel

theorem step187200 : Forces 13 101 12 [1,4,0,0,10,3,0,7,9,11,2,6] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step117365 : Forces 13 101 11 [1,4,0,0,10,3,0,7,9,0,2,6] [] Required := by
  refine splitGap ?_ step187196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187197⟩, step187198⟩, True.intro⟩, True.intro⟩, step187199⟩, True.intro⟩, True.intro⟩, step187200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117366 : Forces 13 101 11 [1,4,0,0,0,3,10,7,9,0,2,6] [] Required := by
  refine priced 10003 [(182,p 0xc98a48c5205a8e4d134618830c2),(1000,p 0x64c5245a9044d2c418820c2),(273,p 0x2c91c318818c2)] ?_
  decide +kernel

theorem step117367 : Forces 13 101 11 [1,4,0,0,0,3,0,7,9,10,2,6] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step63554 : Forces 13 101 10 [1,4,0,0,0,3,0,7,9,0,2,6] [] Required := by
  refine splitGap ?_ step117362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117363⟩, step117364⟩, step117365⟩, True.intro⟩, step117366⟩, True.intro⟩, True.intro⟩, step117367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117368 : Forces 13 101 11 [1,4,0,0,0,3,0,7,0,9,2,6] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step117369 : Forces 13 101 11 [1,4,10,0,0,3,0,7,0,9,2,6] [] Required := by
  refine priced 10 [(1,p 0xb92941120e61a68841842082102),(1,p 0x2e4a504473986922106),(2,p 0x4a521ce71a2108)] ?_
  decide +kernel

theorem step275356 : Forces 13 101 13 [1,4,0,10,0,3,0,7,0,9,2,6] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step275357 : Forces 13 101 13 [1,4,12,10,0,3,0,7,0,9,2,6] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step361153 : Forces 13 101 14 [1,4,0,10,12,3,0,7,0,9,2,6] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step361154 : Forces 13 101 14 [1,4,13,10,12,3,0,7,0,9,2,6] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step409992 : Forces 13 101 15 [1,4,0,10,12,3,13,7,0,9,2,6] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409993 : Forces 13 101 15 [1,4,14,10,12,3,13,7,0,9,2,6] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step409994 : Forces 13 101 15 [1,4,0,10,12,3,13,7,14,9,2,6] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step361155 : Forces 13 101 14 [1,4,0,10,12,3,13,7,0,9,2,6] [] Required := by
  refine splitGap ?_ step409992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409993⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409994⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361156 : Forces 13 101 14 [1,4,0,10,12,3,0,7,13,9,2,6] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step275358 : Forces 13 101 13 [1,4,0,10,12,3,0,7,0,9,2,6] [] Required := by
  refine splitGap ?_ step361153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361154⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361155⟩, True.intro⟩, step361156⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361157 : Forces 13 101 14 [1,4,0,10,0,3,12,7,0,9,2,6] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step361158 : Forces 13 101 14 [1,4,13,10,0,3,12,7,0,9,2,6] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step409995 : Forces 13 101 15 [1,4,0,10,13,3,12,7,0,9,2,6] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409996 : Forces 13 101 15 [1,4,14,10,13,3,12,7,0,9,2,6] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step409997 : Forces 13 101 15 [1,4,0,10,13,3,12,7,14,9,2,6] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step361159 : Forces 13 101 14 [1,4,0,10,13,3,12,7,0,9,2,6] [] Required := by
  refine splitGap ?_ step409995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409996⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409997⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361160 : Forces 13 101 14 [1,4,0,10,0,3,12,7,13,9,2,6] [] Required := by
  refine collision 5 8 8 10 22 ?_
  decide +kernel

theorem step275359 : Forces 13 101 13 [1,4,0,10,0,3,12,7,0,9,2,6] [] Required := by
  refine splitGap ?_ step361157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361158⟩, True.intro⟩, step361159⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361160⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275360 : Forces 13 101 13 [1,4,0,10,0,3,0,7,12,9,2,6] [] Required := by
  refine priced 9996 [(45,p 0x172ce62641483c618830c2),(128,p 0x172ce622414834618830c2),(45,p 0x1528e622394834618830c2),(21,p 0x1120e622394834418820c2),(12,p 0x1120e622314824418820c2),(907,p 0x1120e61e314824418820c2),(21,p 0x1120e61e314824318818c2),(317,p 0x1120e61e31481c318818c2),(66,p 0x448398314a1c318818c2),(140,p 0x3c7398314a1c318818c2)] ?_
  decide +kernel

theorem step187201 : Forces 13 101 12 [1,4,0,10,0,3,0,7,0,9,2,6] [] Required := by
  refine splitGap ?_ step275356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275357⟩, True.intro⟩, step275358⟩, True.intro⟩, step275359⟩, True.intro⟩, step275360⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117370 : Forces 13 101 11 [1,4,0,10,0,3,0,7,0,9,2,6] [] Required := by
  refine advance 9 11 ?_ step187201
  decide +kernel

theorem step275361 : Forces 13 101 13 [1,4,0,0,10,3,0,7,0,9,2,6] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step275362 : Forces 13 101 13 [1,4,12,0,10,3,0,7,0,9,2,6] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step409998 : Forces 13 101 15 [1,4,0,12,10,3,0,7,0,9,2,6] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step434805 : Forces 13 101 16 [1,4,14,12,10,3,0,7,0,9,2,6] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step434806 : Forces 13 101 16 [1,4,14,12,10,3,15,7,0,9,2,6] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step434807 : Forces 13 101 16 [1,4,14,12,10,3,0,7,15,9,2,6] [] Required := by
  refine collision 2 4 8 11 26 ?_
  decide +kernel

theorem step409999 : Forces 13 101 15 [1,4,14,12,10,3,0,7,0,9,2,6] [] Required := by
  refine splitGap ?_ step434805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434806⟩, True.intro⟩, step434807⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410000 : Forces 13 101 15 [1,4,0,12,10,3,14,7,0,9,2,6] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step410001 : Forces 13 101 15 [1,4,0,12,10,3,0,7,14,9,2,6] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step361161 : Forces 13 101 14 [1,4,0,12,10,3,0,7,0,9,2,6] [] Required := by
  refine splitGap ?_ step409998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409999⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410000⟩, True.intro⟩, step410001⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275363 : Forces 13 101 13 [1,4,0,12,10,3,0,7,0,9,2,6] [] Required := by
  refine advance 4 6 ?_ step361161
  decide +kernel

theorem step275364 : Forces 13 101 13 [1,4,0,0,10,3,12,7,0,9,2,6] [] Required := by
  refine priced 5 [(1,p 0xb92940b1c318818c2),(1,p 0x94a448e18c4)] ?_
  decide +kernel

theorem step275365 : Forces 13 101 13 [1,4,0,0,10,3,0,7,12,9,2,6] [] Required := by
  refine priced 9996 [(45,p 0x172ce61272913c618830c2),(128,p 0x172ce610729134618830c2),(45,p 0x1528e610728f34618830c2),(21,p 0x1120e610728f34418820c2),(12,p 0x1120e610728d24418820c2),(907,p 0x1120e60e728d24418820c2),(21,p 0x1120e60e728d24318818c2),(317,p 0x1120e60e728d1c318818c2),(66,p 0x89073091c318818c2),(140,p 0x78e73091c318818c2)] ?_
  decide +kernel

theorem step187202 : Forces 13 101 12 [1,4,0,0,10,3,0,7,0,9,2,6] [] Required := by
  refine splitGap ?_ step275361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275362⟩, step275363⟩, True.intro⟩, True.intro⟩, step275364⟩, True.intro⟩, step275365⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117371 : Forces 13 101 11 [1,4,0,0,10,3,0,7,0,9,2,6] [] Required := by
  refine advance 9 11 ?_ step187202
  decide +kernel

theorem step117372 : Forces 13 101 11 [1,4,0,0,0,3,10,7,0,9,2,6] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step117373 : Forces 13 101 11 [1,4,0,0,0,3,0,7,10,9,2,6] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step63555 : Forces 13 101 10 [1,4,0,0,0,3,0,7,0,9,2,6] [] Required := by
  refine splitGap ?_ step117368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117369⟩, step117370⟩, step117371⟩, True.intro⟩, step117372⟩, True.intro⟩, step117373⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29887 : Forces 13 101 9 [1,4,0,0,0,3,0,7,0,0,2,6] [] Required := by
  refine splitGap ?_ step63549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63550⟩, step63551⟩, step63552⟩, True.intro⟩, step63553⟩, True.intro⟩, step63554⟩, step63555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13750 : Forces 13 101 8 [1,4,0,0,0,3,0,7,0,0,2,6] [] Required := by
  refine advance 10 12 ?_ step29887
  decide +kernel

end Pure13L101
