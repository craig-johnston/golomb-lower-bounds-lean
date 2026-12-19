import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step63556 : Forces 13 101 10 [1,4,0,0,0,3,0,0,7,0,2,6] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step117374 : Forces 13 101 11 [1,4,9,0,0,3,0,0,7,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step117375 : Forces 13 101 11 [1,4,9,10,0,3,0,0,7,0,2,6] [] Required := by
  refine priced 4998 [(156,p 0x1931492e992730f1ca40c51862883142),(625,p 0x3262924d320e61e3148)] ?_
  decide +kernel

theorem step117376 : Forces 13 101 11 [1,4,9,0,10,3,0,0,7,0,2,6] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step117377 : Forces 13 101 11 [1,4,9,0,0,3,10,0,7,0,2,6] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step187203 : Forces 13 101 12 [1,4,9,0,0,3,0,10,7,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step187204 : Forces 13 101 12 [1,4,9,11,0,3,0,10,7,0,2,6] [] Required := by
  refine priced 10001 [(345,p 0xc98a48c52099273111ca40c51862883142),(1379,p 0xc96a49320e61a3148)] ?_
  decide +kernel

theorem step187205 : Forces 13 101 12 [1,4,9,0,11,3,0,10,7,0,2,6] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step187206 : Forces 13 101 12 [1,4,9,0,0,3,11,10,7,0,2,6] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step187207 : Forces 13 101 12 [1,4,9,0,0,3,0,10,7,11,2,6] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step117378 : Forces 13 101 11 [1,4,9,0,0,3,0,10,7,0,2,6] [] Required := by
  refine splitGap ?_ step187203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187204⟩, step187205⟩, True.intro⟩, step187206⟩, True.intro⟩, True.intro⟩, step187207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117379 : Forces 13 101 11 [1,4,9,0,0,3,0,0,7,10,2,6] [] Required := by
  refine priced 3 [(1,p 0x4d11ce61a2908)] ?_
  decide +kernel

theorem step63557 : Forces 13 101 10 [1,4,9,0,0,3,0,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step117374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step117375⟩, step117376⟩, True.intro⟩, step117377⟩, step117378⟩, True.intro⟩, step117379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117380 : Forces 13 101 11 [1,4,0,9,0,3,0,0,7,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step117381 : Forces 13 101 11 [1,4,10,9,0,3,0,0,7,0,2,6] [] Required := by
  refine priced 4998 [(156,p 0x1931492e992730f1ca40c51862883142),(625,p 0x3262924d320e61e3148)] ?_
  decide +kernel

theorem step187208 : Forces 13 101 12 [1,4,0,9,10,3,0,0,7,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step187209 : Forces 13 101 12 [1,4,11,9,10,3,0,0,7,0,2,6] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step187210 : Forces 13 101 12 [1,4,0,9,10,3,11,0,7,0,2,6] [] Required := by
  refine priced 9996 [(370,p 0xc98a4992d07128309414420834618830c2),(926,p 0x3262924c941c420c24418820c2),(185,p 0xb5284210)] ?_
  decide +kernel

theorem step187211 : Forces 13 101 12 [1,4,0,9,10,3,0,11,7,0,2,6] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730839439c834518828c2),(370,p 0xc98a48c520992730839439c82c418820c2)] ?_
  decide +kernel

theorem step187212 : Forces 13 101 12 [1,4,0,9,10,3,0,0,7,11,2,6] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step117382 : Forces 13 101 11 [1,4,0,9,10,3,0,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step187208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187209⟩, True.intro⟩, True.intro⟩, True.intro⟩, step187210⟩, step187211⟩, True.intro⟩, step187212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117383 : Forces 13 101 11 [1,4,0,9,0,3,10,0,7,0,2,6] [] Required := by
  refine priced 10003 [(323,p 0x193149325a0e2d062641483c618830c2),(967,p 0x193149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step117384 : Forces 13 101 11 [1,4,0,9,0,3,0,10,7,0,2,6] [] Required := by
  refine priced 10003 [(313,p 0x19314918a41324e622394834618830c2),(312,p 0x19314916a41324e62239482c418820c2),(313,p 0x19314916a41324e61e31482c418820c2),(312,p 0x19314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step117385 : Forces 13 101 11 [1,4,0,9,0,3,0,0,7,10,2,6] [] Required := by
  refine priced 10002 [(833,p 0x5d320e61e314824418820c2),(834,p 0x4d11ce61e314824418820c2),(1666,p 0x44739c294a)] ?_
  decide +kernel

theorem step63558 : Forces 13 101 10 [1,4,0,9,0,3,0,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step117380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117381⟩, True.intro⟩, step117382⟩, True.intro⟩, step117383⟩, step117384⟩, True.intro⟩, step117385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117386 : Forces 13 101 11 [1,4,0,0,9,3,0,0,7,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step117387 : Forces 13 101 11 [1,4,10,0,9,3,0,0,7,0,2,6] [] Required := by
  refine priced 5000 [(263,p 0x1931492e992730839478c41862083102),(66,p 0xc98a4933c739858841842082102),(1250,p 0x16a5133c73982108)] ?_
  decide +kernel

theorem step117388 : Forces 13 101 11 [1,4,0,10,9,3,0,0,7,0,2,6] [] Required := by
  refine priced 9998 [(217,p 0x19314932a92730939441c834618830c2),(218,p 0x19314932992730939439c834618830c2),(217,p 0x19314932992730839439c834518828c2),(652,p 0xc98a49344839839ca24318818c2)] ?_
  decide +kernel

theorem step187213 : Forces 13 101 12 [1,4,0,0,9,3,10,0,7,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step187214 : Forces 13 101 12 [1,4,11,0,9,3,10,0,7,0,2,6] [] Required := by
  refine priced 16 [(1,p 0xc98a499250712830941478c41862083102),(3,p 0x16a5084202108),(1,p 0xa5284210)] ?_
  decide +kernel

theorem step187215 : Forces 13 101 12 [1,4,0,11,9,3,10,0,7,0,2,6] [] Required := by
  refine priced 10003 [(323,p 0xc98a4992d0716830941442083c618830c2),(967,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step187216 : Forces 13 101 12 [1,4,0,0,9,3,10,11,7,0,2,6] [] Required := by
  refine priced 9997 [(370,p 0x64c52462902d4716a3113c618830c2),(741,p 0x19314914a40d24418820c2),(741,p 0x18c6)] ?_
  decide +kernel

theorem step187217 : Forces 13 101 12 [1,4,0,0,9,3,10,0,7,11,2,6] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step117389 : Forces 13 101 11 [1,4,0,0,9,3,10,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step187213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187214⟩, step187215⟩, True.intro⟩, True.intro⟩, True.intro⟩, step187216⟩, True.intro⟩, step187217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187218 : Forces 13 101 12 [1,4,0,0,9,3,0,10,7,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step187219 : Forces 13 101 12 [1,4,11,0,9,3,0,10,7,0,2,6] [] Required := by
  refine priced 16 [(1,p 0xc98a48c520992730939478c41862083102),(3,p 0x5a943c73982108),(1,p 0x5294)] ?_
  decide +kernel

theorem step187220 : Forces 13 101 12 [1,4,0,11,9,3,0,10,7,0,2,6] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730839439c834518828c2),(370,p 0xc98a48c520992730839439c82c418820c2)] ?_
  decide +kernel

theorem step187221 : Forces 13 101 12 [1,4,0,0,9,3,11,10,7,0,2,6] [] Required := by
  refine priced 9997 [(370,p 0x64c52462902d4716a3113c618830c2),(741,p 0x19314914a40d24418820c2),(741,p 0x18c6)] ?_
  decide +kernel

theorem step187222 : Forces 13 101 12 [1,4,0,0,9,3,0,10,7,11,2,6] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step117390 : Forces 13 101 11 [1,4,0,0,9,3,0,10,7,0,2,6] [] Required := by
  refine splitGap ?_ step187218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187219⟩, step187220⟩, True.intro⟩, True.intro⟩, step187221⟩, True.intro⟩, True.intro⟩, step187222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117391 : Forces 13 101 11 [1,4,0,0,9,3,0,0,7,10,2,6] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step63559 : Forces 13 101 10 [1,4,0,0,9,3,0,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step117386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117387⟩, step117388⟩, True.intro⟩, True.intro⟩, step117389⟩, step117390⟩, True.intro⟩, step117391⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117392 : Forces 13 101 11 [1,4,0,0,0,3,9,0,7,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step117393 : Forces 13 101 11 [1,4,10,0,0,3,9,0,7,0,2,6] [] Required := by
  refine priced 10000 [(508,p 0x193149264a0e25062268841842082102),(1017,p 0x193149264a0e21061e68841842082102),(170,p 0x192d4926420e21061e2108),(678,p 0x21081a2108)] ?_
  decide +kernel

theorem step117394 : Forces 13 101 11 [1,4,0,10,0,3,9,0,7,0,2,6] [] Required := by
  refine priced 10003 [(323,p 0x193149325a0e2d062641483c618830c2),(967,p 0x193149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step187223 : Forces 13 101 12 [1,4,0,0,10,3,9,0,7,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step187224 : Forces 13 101 12 [1,4,11,0,10,3,9,0,7,0,2,6] [] Required := by
  refine priced 2 [(1,p 0x16a5084202108),(1,p 0x84202108)] ?_
  decide +kernel

theorem step187225 : Forces 13 101 12 [1,4,0,11,10,3,9,0,7,0,2,6] [] Required := by
  refine priced 10003 [(323,p 0xc98a4992d0716830941442083c618830c2),(967,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step187226 : Forces 13 101 12 [1,4,0,0,10,3,9,11,7,0,2,6] [] Required := by
  refine priced 9997 [(370,p 0x64c52462902d4716a3113c618830c2),(741,p 0x19314914a40d24418820c2),(741,p 0x18c6)] ?_
  decide +kernel

theorem step187227 : Forces 13 101 12 [1,4,0,0,10,3,9,0,7,11,2,6] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step117395 : Forces 13 101 11 [1,4,0,0,10,3,9,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step187223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187224⟩, step187225⟩, True.intro⟩, True.intro⟩, True.intro⟩, step187226⟩, True.intro⟩, step187227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117396 : Forces 13 101 11 [1,4,0,0,0,3,9,10,7,0,2,6] [] Required := by
  refine priced 9999 [(513,p 0x64c5245a9044f24418820c2),(256,p 0x32629244d24418820c2),(513,p 0x325a9244d24418820c2),(256,p 0x325a923cd24418820c2),(257,p 0x5a943491c318818c2)] ?_
  decide +kernel

theorem step117397 : Forces 13 101 11 [1,4,0,0,0,3,9,0,7,10,2,6] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step63560 : Forces 13 101 10 [1,4,0,0,0,3,9,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step117392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117393⟩, step117394⟩, step117395⟩, True.intro⟩, True.intro⟩, step117396⟩, True.intro⟩, step117397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117398 : Forces 13 101 11 [1,4,0,0,0,3,0,9,7,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step187228 : Forces 13 101 12 [1,4,10,0,0,3,0,9,7,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step187229 : Forces 13 101 12 [1,4,10,11,0,3,0,9,7,0,2,6] [] Required := by
  refine priced 9998 [(333,p 0xc98a48c52099273111ca40c51862883142),(667,p 0x3262922d482649cc3c62902946),(333,p 0xc96a49324e61e3148)] ?_
  decide +kernel

theorem step187230 : Forces 13 101 12 [1,4,10,0,11,3,0,9,7,0,2,6] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step187231 : Forces 13 101 12 [1,4,10,0,0,3,11,9,7,0,2,6] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step187232 : Forces 13 101 12 [1,4,10,0,0,3,0,9,7,11,2,6] [] Required := by
  refine priced 18 [(1,p 0x1324e62278a41852082902),(1,p 0x1320e61e68841842082102),(1,p 0x111ce61a2908)] ?_
  decide +kernel

theorem step117399 : Forces 13 101 11 [1,4,10,0,0,3,0,9,7,0,2,6] [] Required := by
  refine splitGap ?_ step187228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187229⟩, step187230⟩, True.intro⟩, step187231⟩, True.intro⟩, True.intro⟩, step187232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117400 : Forces 13 101 11 [1,4,0,10,0,3,0,9,7,0,2,6] [] Required := by
  refine priced 10003 [(313,p 0x19314918a41324e622394834618830c2),(312,p 0x19314916a41324e62239482c418820c2),(313,p 0x19314916a41324e61e31482c418820c2),(312,p 0x19314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step187233 : Forces 13 101 12 [1,4,0,0,10,3,0,9,7,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step187234 : Forces 13 101 12 [1,4,11,0,10,3,0,9,7,0,2,6] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step187235 : Forces 13 101 12 [1,4,0,11,10,3,0,9,7,0,2,6] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730839439c834518828c2),(370,p 0xc98a48c520992730839439c82c418820c2)] ?_
  decide +kernel

theorem step187236 : Forces 13 101 12 [1,4,0,0,10,3,11,9,7,0,2,6] [] Required := by
  refine priced 9997 [(370,p 0x64c52462902d4716a3113c618830c2),(741,p 0x19314914a40d24418820c2),(741,p 0x18c6)] ?_
  decide +kernel

theorem step187237 : Forces 13 101 12 [1,4,0,0,10,3,0,9,7,11,2,6] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step117401 : Forces 13 101 11 [1,4,0,0,10,3,0,9,7,0,2,6] [] Required := by
  refine splitGap ?_ step187233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187234⟩, step187235⟩, True.intro⟩, True.intro⟩, step187236⟩, True.intro⟩, True.intro⟩, step187237⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117402 : Forces 13 101 11 [1,4,0,0,0,3,10,9,7,0,2,6] [] Required := by
  refine priced 10003 [(182,p 0xc98a48c5205a8e4d134618830c2),(1000,p 0x64c5245a9044d2c418820c2),(273,p 0x2c91c318818c2)] ?_
  decide +kernel

theorem step117403 : Forces 13 101 11 [1,4,0,0,0,3,0,9,7,10,2,6] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step63561 : Forces 13 101 10 [1,4,0,0,0,3,0,9,7,0,2,6] [] Required := by
  refine splitGap ?_ step117398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117399⟩, step117400⟩, step117401⟩, True.intro⟩, step117402⟩, True.intro⟩, True.intro⟩, step117403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63562 : Forces 13 101 10 [1,4,0,0,0,3,0,0,7,9,2,6] [] Required := by
  refine priced 9997 [(45,p 0xcae59cc4d13c618830c2),(128,p 0xcae59cc45134618830c2),(45,p 0xcaa51cc44f34618830c2),(21,p 0xca241cc44f34418820c2),(12,p 0xca241cc44d24418820c2),(145,p 0xca241cc3cd24418820c2),(762,p 0xaa241cc3cd24418820c2),(21,p 0xaa241cc3cd24318818c2),(157,p 0xaa241cc3cd1c318818c2),(20,p 0x9a241cc3cd1c318818c2),(140,p 0x8a241cc3cd1c318818c2),(66,p 0x8a241cc3491c318818c2),(140,p 0x89e39cc3491c318818c2)] ?_
  decide +kernel

theorem step29888 : Forces 13 101 9 [1,4,0,0,0,3,0,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step63556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63557⟩, step63558⟩, step63559⟩, True.intro⟩, step63560⟩, step63561⟩, True.intro⟩, step63562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13751 : Forces 13 101 8 [1,4,0,0,0,3,0,0,7,0,2,6] [] Required := by
  refine advance 10 12 ?_ step29888
  decide +kernel

theorem step13752 : Forces 13 101 8 [1,4,0,0,0,3,0,0,0,7,2,6] [] Required := by
  refine priced 10002 [(1071,p 0x32aa241cc3cd24418820c2),(358,p 0x32aa241cc3cd24318818c2),(357,p 0x2a8a239cc3491c318818c2),(357,p 0xaa239ce3491c318818c2),(1428,p 0x111ce7162108)] ?_
  decide +kernel

theorem step2615 : Forces 13 101 6 [1,0,4,0,0,3,0,0,0,0,2,0] [5] Required := by
  refine priced 18 [(1,p 0x64c62ccb2ca649cc44f1483162882),(1,p 0x64c62ccb29a641cc3cd1083122082),(1,p 0x19318b329a688e730d14840e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step2616 : Forces 13 101 6 [1,5,4,0,0,3,0,0,0,0,2,0] [] Required := by
  refine priced 10001 [(35,p 0x3263166595d324e62278c41862083102),(528,p 0x3263166595d320e61e58a41852082902),(176,p 0x3263166574d320e61a48841842082102),(529,p 0x3263166554d120e61a48841842082102),(176,p 0xc98c5974d33c73986922106),(528,p 0xc98c5974d13c73986922106),(915,p 0xc98c5954d11ce71a2108),(176,p 0xc98c5954d11ce7162108),(1022,p 0xc98c59344739c294a)] ?_
  decide +kernel

theorem step2617 : Forces 13 101 6 [1,0,4,5,0,3,0,0,0,0,2,0] [] Required := by
  refine priced 10003 [(198,p 0x3263166596592ce622414820a31a3082),(39,p 0x32631665965724e61e39481ca3162882),(237,p 0x3263166595d520e61e314818a3162882),(40,p 0x3263166595d320e61e314818a3122082),(277,p 0x3263166594d320e61e314814a3122082),(39,p 0x3263166594d320e61a314814a3122082),(296,p 0x3263166554d120e61a294814a3122082),(317,p 0x19318b32aa6890730d14a4122082)] ?_
  decide +kernel

theorem step2618 : Forces 13 101 6 [1,0,4,0,5,3,0,0,0,0,2,0] [] Required := by
  refine priced 10001 [(174,p 0x32631665965930e616729120831e3882),(478,p 0x32631665965324e612728f18831a3082),(218,p 0x3263166574cf1ce60e728b10830e1882),(565,p 0xc98c5974d11ce70e1882)] ?_
  decide +kernel

theorem step2619 : Forces 13 101 6 [1,0,4,0,0,3,5,0,0,0,2,0] [] Required := by
  refine priced 10000 [(73,p 0x32631665964c41c620c5d12083224082),(31,p 0x32631665964c41c620c5d120831e3882),(73,p 0x32631665964c41c5a0c4d120831e3882),(1073,p 0x3263166594c941c420c3cd1083122082),(52,p 0x3263166534c841c420c3c910830e1882),(73,p 0xc98c5994d3210710830f10840e1882),(21,p 0xc98c5974d3210710830f10840e1882),(31,p 0xc98c5974d1210710830f10840e1882),(21,p 0x3263165d344841c420c1ca50e1882),(73,p 0x19318b2e9a2420e1ca50e1882),(52,p 0x3263162d4a22420e18a50e1882)] ?_
  decide +kernel

theorem step2620 : Forces 13 101 6 [1,0,4,0,0,3,0,5,0,0,2,0] [] Required := by
  refine priced 10002 [(411,p 0x32631665931282a49cc44d1883162882),(222,p 0x32631665931282649cc44d1883162882),(126,p 0x3263166592d282641cc44d1483162882),(159,p 0x32631665729282641cc44b1483162882),(601,p 0x32631665325282241cc34910830e1882),(32,p 0xc98c5994c94a041ce2c910830e1882),(31,p 0x3263165494a441ce14a50e1882),(665,p 0x6318)] ?_
  decide +kernel

theorem step2621 : Forces 13 101 6 [1,0,4,0,0,3,0,0,5,0,2,0] [] Required := by
  refine priced 10001 [(250,p 0x32631664c524cae51cc4cf1c831a3082),(500,p 0x32631664c524ba649cc3cd1883122082),(250,p 0x32631664c5249a641cc3cd1083122082),(167,p 0x32631664b52499e39cc34910830e1882),(333,p 0xc98c58b52899e39cc34910830e1882),(250,p 0x64c62c89e39cc18a50e1882)] ?_
  decide +kernel

theorem step2622 : Forces 13 101 6 [1,0,4,0,0,3,0,0,0,5,2,0] [] Required := by
  refine priced 10000 [(48,p 0x326316318a32cae51cc4d120831a3082),(104,p 0x326316318a32cae51cc4cf1c831a3082),(48,p 0x326316318a32cae51cc44f1c831a3082),(19,p 0x326316318a32cae41cc44f1c83162882),(200,p 0x326316318a32cae41cc44d1883162882),(200,p 0x326316318a32caa41cc44d1883162882),(19,p 0x326316318a32baa41cc44d1883162882),(19,p 0x326316318a32ba241cc3cd1483162882),(57,p 0x326316318a32ba241cc3cb1483122082),(38,p 0x326316318a32aa241cc3cb1483122082),(19,p 0x326316318a2aaa241cc34b1483122082),(915,p 0x326316318a2a8a239cc34910830e1882)] ?_
  decide +kernel

theorem step6546 : Forces 13 101 7 [1,0,4,0,0,3,0,0,0,0,2,5] [6] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f1483162882),(1,p 0xcb29a641cc3cd1083122082),(1,p 0x329a688e730d14840e1882)] ?_
  decide +kernel

theorem step6547 : Forces 13 101 7 [1,6,4,0,0,3,0,0,0,0,2,5] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step6548 : Forces 13 101 7 [1,0,4,6,0,3,0,0,0,0,2,5] [] Required := by
  refine priced 10003 [(198,p 0x6596592ce622414820a31a3082),(39,p 0x65965724e61e39481ca3162882),(237,p 0x6595d520e61e314818a3162882),(40,p 0x6595d320e61e314818a3122082),(277,p 0x6594d320e61e314814a3122082),(39,p 0x6594d320e61a314814a3122082),(296,p 0x6554d120e61a294814a3122082),(317,p 0x32aa6890730d14a4122082)] ?_
  decide +kernel

theorem step6549 : Forces 13 101 7 [1,0,4,0,6,3,0,0,0,0,2,5] [] Required := by
  refine priced 10000 [(776,p 0x6595d324e610728d1883162882),(172,p 0x65955320e610728d18830e1882),(173,p 0x6574d120e610728b14830e1882),(172,p 0x6574d11ce60e728b10830e1882),(431,p 0x5d344f1ce60e1882)] ?_
  decide +kernel

theorem step6550 : Forces 13 101 7 [1,0,4,0,0,3,6,0,0,0,2,5] [] Required := by
  refine priced 16 [(1,p 0x6594c941c4a0c44d1883122082),(1,p 0x6594c941c420c3cd1083122082),(1,p 0x6554c841c420c3c910830e1882)] ?_
  decide +kernel

theorem step6551 : Forces 13 101 7 [1,0,4,0,0,3,0,6,0,0,2,5] [] Required := by
  refine priced 10000 [(455,p 0x65931282649cc44d1883162882),(454,p 0x6592d282641cc44d1883122082),(455,p 0x65325282241cc34910830e1882),(454,p 0x5d325282239cc34910830e1882)] ?_
  decide +kernel

theorem step6552 : Forces 13 101 7 [1,0,4,0,0,3,0,0,6,0,2,5] [] Required := by
  refine priced 10000 [(588,p 0x64c524ba649cc44d1883122082),(588,p 0x64c524aa649cc3cd1883122082),(589,p 0x2d4a2278e730d10840e1882),(294,p 0xa1082)] ?_
  decide +kernel

theorem step6553 : Forces 13 101 7 [1,0,4,0,0,3,0,0,0,6,2,5] [] Required := by
  refine priced 10001 [(570,p 0x32ca641cc44d1883122082),(63,p 0x32aa641cc3cd1883122082),(253,p 0x32aa241cc3cd1883122082),(63,p 0x329a241cc3cd1083122082),(380,p 0x329a241cc3cb10830e1882),(696,p 0x2689e39cc34910830e1882),(760,p 0x2239ce)] ?_
  decide +kernel

theorem step2623 : Forces 13 101 6 [1,0,4,0,0,3,0,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step6546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6547⟩, True.intro⟩, step6548⟩, step6549⟩, True.intro⟩, step6550⟩, step6551⟩, step6552⟩, step6553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step860 : Forces 13 101 5 [1,0,4,0,0,3,0,0,0,0,2,0] [] Required := by
  refine splitGap ?_ step2615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step2616⟩, True.intro⟩, step2617⟩, step2618⟩, True.intro⟩, step2619⟩, step2620⟩, step2621⟩, step2622⟩, True.intro⟩, step2623⟩
  decide +kernel

theorem step2624 : Forces 13 101 6 [1,0,0,4,0,3,0,0,0,0,2,0] [5] Required := by
  refine priced 18 [(1,p 0x64c62ccb2ca649cc4472905962882),(1,p 0x64c62ccb29a641cc3c62904922082),(1,p 0x64c62cca69a239cc34529038e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step2625 : Forces 13 101 6 [1,5,0,4,0,3,0,0,0,0,2,0] [] Required := by
  refine priced 10002 [(471,p 0x32631665965724e622414834518828c2),(117,p 0x3263166595d320e61e39482c518820c2),(118,p 0x3263166594d320e61e39482c418820c2),(118,p 0x3263166594d320e61e314824418820c2),(117,p 0x3263166594d120e61e314824418820c2),(353,p 0x3263166574d120e61a314824418820c2),(1177,p 0x326316),(2353,p 0x6318)] ?_
  decide +kernel

theorem step2626 : Forces 13 101 6 [1,0,5,4,0,3,0,0,0,0,2,0] [] Required := by
  refine priced 10003 [(198,p 0x3263166596592ce622414820a31a3082),(39,p 0x32631665965724e61e39481ca3162882),(237,p 0x3263166595d520e61e314818a3162882),(40,p 0x3263166595d320e61e314818a3122082),(277,p 0x3263166594d320e61e314814a3122082),(39,p 0x3263166594d320e61a314814a3122082),(296,p 0x3263166554d120e61a294814a3122082),(317,p 0x19318b32aa6890730d14a4122082)] ?_
  decide +kernel

theorem step2627 : Forces 13 101 6 [1,0,0,4,5,3,0,0,0,0,2,0] [] Required := by
  refine priced 10003 [(61,p 0x32631665965930e618728739079e3882),(106,p 0x32631665965324e612728739079a3082),(580,p 0x32631665965324e61072873905962882),(228,p 0x19318b32ba688e730739438e1882),(301,p 0xc98c5994d344739838e1882),(228,p 0xc98c5994d13c739838e1882),(73,p 0xc98c5894a438e1882),(3548,p 0x6318)] ?_
  decide +kernel

theorem step2628 : Forces 13 101 6 [1,0,0,4,0,3,5,0,0,0,2,0] [] Required := by
  refine priced 10002 [(471,p 0x32631665964b41c4a0c4482906962882),(117,p 0x3263166595c941c420c3c72905962082),(118,p 0x3263166594c941c420c3c72905922082),(118,p 0x3263166594c941c420c3c62904922082),(117,p 0x3263166594c841c420c3c62904922082),(353,p 0x3263166574c841c420c3462904922082),(1177,p 0x64c62c1084),(2353,p 0x6318)] ?_
  decide +kernel

theorem step2629 : Forces 13 101 6 [1,0,0,4,0,3,0,5,0,0,2,0] [] Required := by
  refine priced 10002 [(471,p 0x32631665931282e49cc4482906962882),(117,p 0x3263166592d282641cc3c72905962082),(118,p 0x32631665925282641cc3c72905922082),(118,p 0x32631665925282641cc3c62904922082),(117,p 0x32631665925282241cc3c62904922082),(353,p 0x32631665725282241cc3462904922082),(1177,p 0x64c62c1084),(2353,p 0x6318)] ?_
  decide +kernel

theorem step2630 : Forces 13 101 6 [1,0,0,4,0,3,0,0,5,0,2,0] [] Required := by
  refine priced 10002 [(471,p 0x32631664c524cae49cc4482906962882),(117,p 0x32631664c524ba641cc3c72905962082),(118,p 0x32631664c5249a641cc3c72905922082),(118,p 0x32631664c5249a641cc3c62904922082),(117,p 0x32631664c5249a241cc3c62904922082),(353,p 0x32631664b5249a241cc3462904922082),(1177,p 0x64c62c1084),(2353,p 0x6318)] ?_
  decide +kernel

theorem step2631 : Forces 13 101 6 [1,0,0,4,0,3,0,0,0,5,2,0] [] Required := by
  refine priced 10002 [(471,p 0x326316318a32cae49cc4482906962882),(117,p 0x326316318a32ba641cc3c72905962082),(118,p 0x326316318a329a641cc3c72905922082),(118,p 0x326316318a329a641cc3c62904922082),(117,p 0x326316318a329a241cc3c62904922082),(353,p 0x326316318a2e9a241cc3462904922082),(1177,p 0x64c62c1084),(2353,p 0x6318)] ?_
  decide +kernel

theorem step6554 : Forces 13 101 7 [1,0,0,4,0,3,0,0,0,0,2,5] [6] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc4472905962882),(1,p 0xcb29a641cc3c62904922082),(1,p 0xca69a239cc34529038e1882)] ?_
  decide +kernel

theorem step6555 : Forces 13 101 7 [1,6,0,4,0,3,0,0,0,0,2,5] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step6556 : Forces 13 101 7 [1,0,6,4,0,3,0,0,0,0,2,5] [] Required := by
  refine priced 10003 [(198,p 0x6596592ce622414820a31a3082),(39,p 0x65965724e61e39481ca3162882),(237,p 0x6595d520e61e314818a3162882),(40,p 0x6595d320e61e314818a3122082),(277,p 0x6594d320e61e314814a3122082),(39,p 0x6594d320e61a314814a3122082),(296,p 0x6554d120e61a294814a3122082),(317,p 0x32aa6890730d14a4122082)] ?_
  decide +kernel

theorem step6557 : Forces 13 101 7 [1,0,0,4,6,3,0,0,0,0,2,5] [] Required := by
  refine priced 10003 [(244,p 0x65965324e610728839079a3082),(20,p 0x65965324e610728739069a3082),(468,p 0x65965324e61072873905962882),(244,p 0x6595d320e61072873905962882),(20,p 0x6594cf1ce60e72873905962882),(447,p 0x65344f1ce60a1082)] ?_
  decide +kernel

theorem step6558 : Forces 13 101 7 [1,0,0,4,0,3,6,0,0,0,2,5] [] Required := by
  refine priced 10001 [(235,p 0x65964c41c620c4c929089e3882),(101,p 0x6594c941c420c3c72904922082),(771,p 0x6594c941c420c3c62904922082),(101,p 0x6574c841c420c3c62904922082),(67,p 0x6534c841c420c3c62904922082),(269,p 0x5a9421080a1082)] ?_
  decide +kernel

theorem step6559 : Forces 13 101 7 [1,0,0,4,0,3,0,6,0,0,2,5] [] Required := by
  refine priced 10002 [(714,p 0x65931282649cc4482906922082),(715,p 0x65725282241cc3462904922082),(714,p 0xa1082)] ?_
  decide +kernel

theorem step6560 : Forces 13 101 7 [1,0,0,4,0,3,0,0,6,0,2,5] [] Required := by
  refine priced 10004 [(55,p 0x64c524caa49cc4c72906962882),(361,p 0x64c524ca649cc3c72906962882),(221,p 0x64c524ba649cc3c72905922082),(388,p 0x64c524aa649cc3c72905922082),(222,p 0x64c524aa649cc3c62905922082),(27,p 0x64c52499e39cc3c629038a1082),(817,p 0xa1082)] ?_
  decide +kernel

theorem step6561 : Forces 13 101 7 [1,0,0,4,0,3,0,0,0,6,2,5] [] Required := by
  refine priced 10003 [(143,p 0x32cb261cc44829089a3082),(857,p 0x32ba241cc3c72905922082),(286,p 0x32aa241cc3c62905922082),(857,p 0x111ce70a1082)] ?_
  decide +kernel

theorem step2632 : Forces 13 101 6 [1,0,0,4,0,3,0,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step6554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6555⟩, step6556⟩, True.intro⟩, step6557⟩, True.intro⟩, step6558⟩, step6559⟩, step6560⟩, step6561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step861 : Forces 13 101 5 [1,0,0,4,0,3,0,0,0,0,2,0] [] Required := by
  refine splitGap ?_ step2624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step2625⟩, step2626⟩, True.intro⟩, step2627⟩, True.intro⟩, step2628⟩, step2629⟩, step2630⟩, step2631⟩, True.intro⟩, step2632⟩
  decide +kernel

theorem step862 : Forces 13 101 5 [1,0,0,0,4,3,0,0,0,0,2,0] [] Required := by
  refine priced 10002 [(586,p 0x64c62ccb2ca649cc24e51e69a3082),(34,p 0x64c62ccb2ba241cc20e51a48e1882),(368,p 0x64c62ccae9a241cc20e51a38e1882),(226,p 0x64c62ccae9a239cc1ce51638e1882),(118,p 0x64c62ccae99e39cc1ce51638e1882),(226,p 0x3263166534cf1ce61638e1882),(17,p 0x3263165d344739c38a1082),(92,p 0x64c62c5a9421080a1082),(16,p 0x19318b0a1082)] ?_
  decide +kernel

theorem step863 : Forces 13 101 5 [1,0,0,0,0,3,4,0,0,0,2,0] [] Required := by
  refine priced 10002 [(247,p 0x64c62ccb2c98838c4189a279e3882),(103,p 0x64c62ccb2992838841879e4922082),(761,p 0x64c62ccb2992838841879a4922082),(103,p 0x64c62ccaa990838841879a38e1882),(21,p 0x64c62ccaa990838841879238e1882),(61,p 0x64c62ccaa890838841879238e1882),(124,p 0x64c62cba6890838841879238e1882),(123,p 0x19318b14a50842038a1082),(62,p 0xc98c58842038a1082),(123,p 0x19318b0a1082)] ?_
  decide +kernel

theorem step2633 : Forces 13 101 6 [1,0,0,0,0,3,0,4,0,0,2,0] [5] Required := by
  refine priced 18 [(1,p 0x64c62ccb262504c939889e5962882),(1,p 0x64c62ccb24a504c839879a4922082),(1,p 0x64c62cca64a5044739869638e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step2634 : Forces 13 101 6 [1,5,0,0,0,3,0,4,0,0,2,0] [] Required := by
  refine priced 10000 [(333,p 0x32631665931282e59cc45134618830c2),(292,p 0x32631665931282649cc44d34518828c2),(42,p 0x32631665931282649cc44d24418820c2),(166,p 0x3263166572d282241cc3cd24418820c2),(334,p 0x32631665325282241cc34b24318818c2),(166,p 0x32631665325282239cc3491c318818c2),(4667,p 0x6318)] ?_
  decide +kernel

theorem step2635 : Forces 13 101 6 [1,0,5,0,0,3,0,4,0,0,2,0] [] Required := by
  refine priced 10002 [(411,p 0x32631665931282a49cc44d1883162882),(222,p 0x32631665931282649cc44d1883162882),(126,p 0x3263166592d282641cc44d1483162882),(159,p 0x32631665729282641cc44b1483162882),(601,p 0x32631665325282241cc34910830e1882),(32,p 0xc98c5994c94a041ce2c910830e1882),(31,p 0x3263165494a441ce14a50e1882),(665,p 0x6318)] ?_
  decide +kernel

theorem step2636 : Forces 13 101 6 [1,0,0,5,0,3,0,4,0,0,2,0] [] Required := by
  refine priced 10004 [(500,p 0x32631665931282e59cc44829069a3082),(56,p 0x32631665931282649cc44829069a3082),(222,p 0x3263166592d282641cc3462904922082),(333,p 0x32631665325282241cc3462904922082),(111,p 0x3263162d4a0a1082),(445,p 0x19318b0a1082)] ?_
  decide +kernel

theorem step2637 : Forces 13 101 6 [1,0,0,0,5,3,0,4,0,0,2,0] [] Required := by
  refine priced 9998 [(714,p 0x32631665931282e51cc24e52269a3082),(715,p 0xc98c58b52838a1082),(714,p 0x19318b0a1082)] ?_
  decide +kernel

theorem step2638 : Forces 13 101 6 [1,0,0,0,0,3,5,4,0,0,2,0] [] Required := by
  refine priced 9999 [(86,p 0x326316659312818938c498ca68a24082),(29,p 0x326316659312818938c4989a68a24082),(86,p 0x326316659312818938c49899e79e3882),(891,p 0x19318b32c92940949c79a4922082),(431,p 0xc98c5994c94a069638e1882),(3621,p 0x6318)] ?_
  decide +kernel

theorem step2639 : Forces 13 101 6 [1,0,0,0,0,3,0,4,5,0,2,0] [] Required := by
  refine priced 73 [(1,p 0x32631664c524629064c3989a279a3082),(1,p 0x32631664c52462905cb39899e69a3082),(3,p 0x32631664c52462904c939889e5962882),(1,p 0x32631664c52462904c939889a5962882),(1,p 0x32631664c52462904c939869a4922082),(6,p 0x64c62c38a1082)] ?_
  decide +kernel

theorem step2640 : Forces 13 101 6 [1,0,0,0,0,3,0,4,0,5,2,0] [] Required := by
  refine priced 10000 [(185,p 0x326316318a3262504c939889a6922082),(741,p 0x326316318a32625044839889a6922082),(185,p 0x326316318a32625044839889a4922082),(741,p 0xc98c58c6284a5244839869238a1082),(741,p 0x19318b1238a1082),(185,p 0x19318b0a1082)] ?_
  decide +kernel

theorem step6562 : Forces 13 101 7 [1,0,0,0,0,3,0,4,0,0,2,5] [6] Required := by
  refine priced 18 [(1,p 0xcb262504c939889e5962882),(1,p 0xcb24a504c839879a4922082),(1,p 0xca64a5044739869638e1882)] ?_
  decide +kernel

theorem step6563 : Forces 13 101 7 [1,6,0,0,0,3,0,4,0,0,2,5] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step6564 : Forces 13 101 7 [1,0,6,0,0,3,0,4,0,0,2,5] [] Required := by
  refine priced 10000 [(455,p 0x65931282649cc44d1883162882),(454,p 0x6592d282641cc44d1883122082),(455,p 0x65325282241cc34910830e1882),(454,p 0x5d325282239cc34910830e1882)] ?_
  decide +kernel

theorem step6565 : Forces 13 101 7 [1,0,0,6,0,3,0,4,0,0,2,5] [] Required := by
  refine priced 10000 [(769,p 0x65931282649cc4472906922082),(385,p 0x65725282241cc3462904922082),(384,p 0x65325282241cc34629048e1882),(770,p 0xa1082)] ?_
  decide +kernel

theorem step6566 : Forces 13 101 7 [1,0,0,0,6,3,0,4,0,0,2,5] [] Required := by
  refine priced 9998 [(714,p 0x65931282e51cc24e52269a3082),(715,p 0xb52838a1082),(714,p 0x38a1082)] ?_
  decide +kernel

theorem step6567 : Forces 13 101 7 [1,0,0,0,0,3,6,4,0,0,2,5] [] Required := by
  refine priced 10004 [(211,p 0x659312818938c4989a689a3082),(315,p 0x6592d2812938949889a4922082),(185,p 0x653252812938949869648e1882),(1131,p 0x194c94a069638e1882),(184,p 0x174c94a069238e1882)] ?_
  decide +kernel

theorem step6568 : Forces 13 101 7 [1,0,0,0,0,3,0,4,6,0,2,5] [] Required := by
  refine priced 10003 [(526,p 0x64c524629054939899a6962882),(527,p 0x64c52462904c939899a5922082),(1052,p 0x1238a1082)] ?_
  decide +kernel

theorem step6569 : Forces 13 101 7 [1,0,0,0,0,3,0,4,0,6,2,5] [] Required := by
  refine priced 10000 [(333,p 0x32625054939889e6922082),(667,p 0x32625044839889a5922082),(333,p 0x2a4a5044839869648e1882),(1334,p 0x739c59238a1082)] ?_
  decide +kernel

theorem step2641 : Forces 13 101 6 [1,0,0,0,0,3,0,4,0,0,2,5] [] Required := by
  refine splitGap ?_ step6562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6563⟩, step6564⟩, step6565⟩, step6566⟩, True.intro⟩, step6567⟩, True.intro⟩, step6568⟩, step6569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step864 : Forces 13 101 5 [1,0,0,0,0,3,0,4,0,0,2,0] [] Required := by
  refine splitGap ?_ step2633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step2634⟩, step2635⟩, step2636⟩, step2637⟩, True.intro⟩, step2638⟩, True.intro⟩, step2639⟩, step2640⟩, True.intro⟩, step2641⟩
  decide +kernel

end Pure13L101
