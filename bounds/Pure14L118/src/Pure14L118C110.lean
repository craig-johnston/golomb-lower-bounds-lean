import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step13305 : Forces 14 118 10 [1,7,6,0,0,4,0,0,0,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5d524e62278c41852082902),(2,p 0x1b6d555320e61e68841842082102),(2,p 0x1b5534d11ce61a2108)] ?_
  decide +kernel

theorem step13306 : Forces 14 118 10 [1,7,6,9,0,4,0,0,0,0,0,2,3] [] Required := by
  refine priced 10000 [(196,p 0xdb6daaa9273111ca40e51862883142),(327,p 0x36daaaa641cc3c62902946),(588,p 0x1b6d555320e61e3148),(327,p 0x1b6d555120e61a3148),(261,p 0x1b5554d120e61a3148),(66,p 0xaa64210)] ?_
  decide +kernel

theorem step13307 : Forces 14 118 10 [1,7,6,0,9,4,0,0,0,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step13308 : Forces 14 118 10 [1,7,6,0,0,4,9,0,0,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step25239 : Forces 14 118 11 [1,7,6,0,0,4,0,9,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e62278c41852082902),(2,p 0xdb6a94941320e61e68841842082102),(2,p 0xdaa99294111ce61a2108)] ?_
  decide +kernel

theorem step25240 : Forces 14 118 11 [1,7,6,10,0,4,0,9,0,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1b6d529282641cc3c62902946)] ?_
  decide +kernel

theorem step25241 : Forces 14 118 11 [1,7,6,0,10,4,0,9,0,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step25242 : Forces 14 118 11 [1,7,6,0,0,4,10,9,0,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step46860 : Forces 14 118 12 [1,7,6,0,0,4,0,9,10,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step46861 : Forces 14 118 12 [1,7,6,11,0,4,0,9,10,0,0,2,3] [] Required := by
  refine priced 10001 [(357,p 0x36d9aa48b520a9273111ca40c51862883142),(714,p 0x6d9294914a41320e61a3148),(358,p 0x6d9294914a41120e61a3148),(357,p 0x36a94a49120e61a2948)] ?_
  decide +kernel

theorem step46862 : Forces 14 118 12 [1,7,6,0,11,4,0,9,10,0,0,2,3] [] Required := by
  refine priced 9999 [(714,p 0x36d9aa48c520a94730939478c41862083102),(715,p 0x3652943c73982108)] ?_
  decide +kernel

theorem step46863 : Forces 14 118 12 [1,7,6,0,0,4,11,9,10,0,0,2,3] [] Required := by
  refine priced 9999 [(357,p 0x36d9aa48c520528e29462678e41862083102),(357,p 0xdb2529229481e68841842082102),(1429,p 0x1b54a5246922106)] ?_
  decide +kernel

theorem step85384 : Forces 14 118 13 [1,7,6,0,0,4,0,9,10,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step85385 : Forces 14 118 13 [1,7,6,12,0,4,0,9,10,11,0,2,3] [] Required := by
  refine priced 9999 [(588,p 0x1b356a1ab48c5a0a9473111ca40c51862883142),(1177,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step85386 : Forces 14 118 13 [1,7,6,0,12,4,0,9,10,11,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(370,p 0x6ad63c73982108),(370,p 0x39ce)] ?_
  decide +kernel

theorem step85387 : Forces 14 118 13 [1,7,6,0,0,4,12,9,10,11,0,2,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step85388 : Forces 14 118 13 [1,7,6,0,0,4,0,9,10,11,12,2,3] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step46864 : Forces 14 118 12 [1,7,6,0,0,4,0,9,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step85384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85385⟩, step85386⟩, True.intro⟩, step85387⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46865 : Forces 14 118 12 [1,7,6,0,0,4,0,9,10,0,11,2,3] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step25243 : Forces 14 118 11 [1,7,6,0,0,4,0,9,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step46860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46861⟩, step46862⟩, True.intro⟩, step46863⟩, True.intro⟩, True.intro⟩, step46864⟩, step46865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46866 : Forces 14 118 12 [1,7,6,0,0,4,0,9,0,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step46867 : Forces 14 118 12 [1,7,6,11,0,4,0,9,0,10,0,2,3] [] Required := by
  refine priced 10000 [(435,p 0x366ad46cc4a0a9473111ca40c51862883142),(869,p 0x6cd5a8a94941320e61e3148)] ?_
  decide +kernel

theorem step85389 : Forces 14 118 13 [1,7,6,0,11,4,0,9,0,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step85390 : Forces 14 118 13 [1,7,6,12,11,4,0,9,0,10,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step85391 : Forces 14 118 13 [1,7,6,0,11,4,12,9,0,10,0,2,3] [] Required := by
  refine priced 10002 [(1333,p 0x6cd5a8a94940949c68a41842082102),(334,p 0xd9ab5152928122106),(2000,p 0x4a52)] ?_
  decide +kernel

theorem step180613 : Forces 14 118 17 [1,7,6,0,11,4,0,9,12,10,0,2,3] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step180614 : Forces 14 118 17 [1,7,6,16,11,4,0,9,12,10,0,2,3] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step180615 : Forces 14 118 17 [1,7,6,0,11,4,16,9,12,10,0,2,3] [] Required := by
  refine collision 4 7 7 10 31 ?_
  decide +kernel

theorem step180616 : Forces 14 118 17 [1,7,6,0,11,4,0,9,12,10,16,2,3] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step173549 : Forces 14 118 16 [1,7,6,0,11,4,0,9,12,10,0,2,3] [] Required := by
  refine splitGap ?_ step180613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180614⟩, True.intro⟩, True.intro⟩, step180615⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160388 : Forces 14 118 15 [1,7,6,0,11,4,0,9,12,10,0,2,3] [] Required := by
  refine advance 4 6 ?_ step173549
  decide +kernel

theorem step132266 : Forces 14 118 14 [1,7,6,0,11,4,0,9,12,10,0,2,3] [] Required := by
  refine advance 0 3 ?_ step160388
  decide +kernel

theorem step85392 : Forces 14 118 13 [1,7,6,0,11,4,0,9,12,10,0,2,3] [] Required := by
  refine advance 1 3 ?_ step132266
  decide +kernel

theorem step85393 : Forces 14 118 13 [1,7,6,0,11,4,0,9,0,10,12,2,3] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step46868 : Forces 14 118 12 [1,7,6,0,11,4,0,9,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step85389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85390⟩, True.intro⟩, True.intro⟩, step85391⟩, True.intro⟩, step85392⟩, True.intro⟩, step85393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46869 : Forces 14 118 12 [1,7,6,0,0,4,11,9,0,10,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x366ad454a4a04a4e25262268a41842082102),(1,p 0x6ad65494a06922106)] ?_
  decide +kernel

theorem step85394 : Forces 14 118 13 [1,7,6,0,0,4,0,9,11,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step85395 : Forces 14 118 13 [1,7,6,12,0,4,0,9,11,10,0,2,3] [] Required := by
  refine priced 10000 [(435,p 0x1b356a1ab48c5a0a9473111ca40c51862883142),(869,p 0xd9ab51320e61e3148)] ?_
  decide +kernel

theorem step85396 : Forces 14 118 13 [1,7,6,0,12,4,0,9,11,10,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(370,p 0x6ad63c73982108),(370,p 0x39ce)] ?_
  decide +kernel

theorem step85397 : Forces 14 118 13 [1,7,6,0,0,4,12,9,11,10,0,2,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step85398 : Forces 14 118 13 [1,7,6,0,0,4,0,9,11,10,12,2,3] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step46870 : Forces 14 118 12 [1,7,6,0,0,4,0,9,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step85394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85395⟩, step85396⟩, True.intro⟩, step85397⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46871 : Forces 14 118 12 [1,7,6,0,0,4,0,9,0,10,11,2,3] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step25244 : Forces 14 118 11 [1,7,6,0,0,4,0,9,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step46866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46867⟩, step46868⟩, True.intro⟩, step46869⟩, True.intro⟩, step46870⟩, True.intro⟩, step46871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25245 : Forces 14 118 11 [1,7,6,0,0,4,0,9,0,0,10,2,3] [] Required := by
  refine priced 10002 [(1429,p 0x36a94941320e61e68841842082102),(1428,p 0x2a4a521ce71a2108)] ?_
  decide +kernel

theorem step13309 : Forces 14 118 10 [1,7,6,0,0,4,0,9,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step25239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25240⟩, step25241⟩, True.intro⟩, step25242⟩, True.intro⟩, step25243⟩, step25244⟩, step25245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25246 : Forces 14 118 11 [1,7,6,0,0,4,0,0,9,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e62278c41852082902),(2,p 0xdb6529255320e61e68841842082102),(2,p 0x3652944d11ce61a2108)] ?_
  decide +kernel

theorem step25247 : Forces 14 118 11 [1,7,6,10,0,4,0,0,9,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0xdaa52924d11ce61a2948)] ?_
  decide +kernel

theorem step25248 : Forces 14 118 11 [1,7,6,0,10,4,0,0,9,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step25249 : Forces 14 118 11 [1,7,6,0,0,4,10,0,9,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step25250 : Forces 14 118 11 [1,7,6,0,0,4,0,10,9,0,0,2,3] [] Required := by
  refine priced 9999 [(588,p 0x6db354918a41528e62278c41862083102),(1177,p 0xdaa52924473986922106)] ?_
  decide +kernel

theorem step46872 : Forces 14 118 12 [1,7,6,0,0,4,0,0,9,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e62278c41852082902),(2,p 0x366ad455320e61e68841842082102),(2,p 0x6ad64d11ce61a2108)] ?_
  decide +kernel

theorem step46873 : Forces 14 118 12 [1,7,6,11,0,4,0,0,9,10,0,2,3] [] Required := by
  refine priced 10003 [(215,p 0x366ad435692aa9473111ca40e51862883142),(323,p 0x366ad435692a992730f18a40c51862883142),(1720,p 0x1ab593447398314a)] ?_
  decide +kernel

theorem step46874 : Forces 14 118 12 [1,7,6,0,11,4,0,0,9,10,0,2,3] [] Required := by
  refine priced 9999 [(714,p 0x366ad4356932a94730939478c41862083102),(715,p 0x1ab5913c73982108)] ?_
  decide +kernel

theorem step85399 : Forces 14 118 13 [1,7,6,0,0,4,11,0,9,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step85400 : Forces 14 118 13 [1,7,6,12,0,4,11,0,9,10,0,2,3] [] Required := by
  refine priced 10004 [(417,p 0x1b356a1ab49529071483111ca40e51862883142),(2083,p 0x1ab588420314a),(3750,p 0x4210)] ?_
  decide +kernel

theorem step85401 : Forces 14 118 13 [1,7,6,0,12,4,11,0,9,10,0,2,3] [] Required := by
  refine priced 9999 [(714,p 0x1b356a1ab499290714830941478c41862083102),(715,p 0x1ab5884202108)] ?_
  decide +kernel

theorem step85402 : Forces 14 118 13 [1,7,6,0,0,4,11,12,9,10,0,2,3] [] Required := by
  refine priced 10000 [(3333,p 0xd5ac6922106),(3334,p 0x162108)] ?_
  decide +kernel

theorem step85403 : Forces 14 118 13 [1,7,6,0,0,4,11,0,9,10,12,2,3] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step46875 : Forces 14 118 12 [1,7,6,0,0,4,11,0,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step85399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85400⟩, step85401⟩, True.intro⟩, True.intro⟩, step85402⟩, True.intro⟩, True.intro⟩, step85403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85404 : Forces 14 118 13 [1,7,6,0,0,4,0,11,9,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step85405 : Forces 14 118 13 [1,7,6,12,0,4,0,11,9,10,0,2,3] [] Required := by
  refine priced 9999 [(588,p 0x1b356a1ab48c5a0a9473111ca40c51862883142),(1177,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step85406 : Forces 14 118 13 [1,7,6,0,12,4,0,11,9,10,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(370,p 0x6ad63c73982108),(370,p 0x39ce)] ?_
  decide +kernel

theorem step85407 : Forces 14 118 13 [1,7,6,0,0,4,12,11,9,10,0,2,3] [] Required := by
  refine priced 10000 [(3333,p 0xd5ac6922106),(3334,p 0x162108)] ?_
  decide +kernel

theorem step85408 : Forces 14 118 13 [1,7,6,0,0,4,0,11,9,10,12,2,3] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step46876 : Forces 14 118 12 [1,7,6,0,0,4,0,11,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step85404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85405⟩, step85406⟩, True.intro⟩, step85407⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46877 : Forces 14 118 12 [1,7,6,0,0,4,0,0,9,10,11,2,3] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step25251 : Forces 14 118 11 [1,7,6,0,0,4,0,0,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step46872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46873⟩, step46874⟩, True.intro⟩, step46875⟩, step46876⟩, True.intro⟩, True.intro⟩, step46877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25252 : Forces 14 118 11 [1,7,6,0,0,4,0,0,9,0,10,2,3] [] Required := by
  refine priced 9998 [(833,p 0x366a9255320e61e68841842082102),(2500,p 0x14a5113c73986922106)] ?_
  decide +kernel

theorem step13310 : Forces 14 118 10 [1,7,6,0,0,4,0,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step25246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25247⟩, step25248⟩, True.intro⟩, step25249⟩, step25250⟩, True.intro⟩, step25251⟩, step25252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25253 : Forces 14 118 11 [1,7,6,0,0,4,0,0,0,9,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e62278c41852082902),(2,p 0xd9ab51555320e61e68841842082102),(2,p 0x1ab5934d11ce61a2108)] ?_
  decide +kernel

theorem step25254 : Forces 14 118 11 [1,7,6,10,0,4,0,0,0,9,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1b356a2aaa641cc3c62902946)] ?_
  decide +kernel

theorem step25255 : Forces 14 118 11 [1,7,6,0,10,4,0,0,0,9,0,2,3] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step25256 : Forces 14 118 11 [1,7,6,0,0,4,10,0,0,9,0,2,3] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step46878 : Forces 14 118 12 [1,7,6,0,0,4,0,10,0,9,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step46879 : Forces 14 118 12 [1,7,6,11,0,4,0,10,0,9,0,2,3] [] Required := by
  refine priced 10000 [(435,p 0x366ad46cc4a0a9473111ca40c51862883142),(869,p 0x6cd5a8a94941320e61e3148)] ?_
  decide +kernel

theorem step85409 : Forces 14 118 13 [1,7,6,0,11,4,0,10,0,9,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step85410 : Forces 14 118 13 [1,7,6,12,11,4,0,10,0,9,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step85411 : Forces 14 118 13 [1,7,6,0,11,4,12,10,0,9,0,2,3] [] Required := by
  refine priced 10002 [(1333,p 0x6cd5a8a94940949c68a41842082102),(334,p 0xd9ab5152928122106),(2000,p 0x4a52)] ?_
  decide +kernel

theorem step180617 : Forces 14 118 17 [1,7,6,0,11,4,0,10,12,9,0,2,3] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step180618 : Forces 14 118 17 [1,7,6,16,11,4,0,10,12,9,0,2,3] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step180619 : Forces 14 118 17 [1,7,6,0,11,4,16,10,12,9,0,2,3] [] Required := by
  refine collision 4 7 7 10 31 ?_
  decide +kernel

theorem step180620 : Forces 14 118 17 [1,7,6,0,11,4,0,10,12,9,16,2,3] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step173550 : Forces 14 118 16 [1,7,6,0,11,4,0,10,12,9,0,2,3] [] Required := by
  refine splitGap ?_ step180617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180618⟩, True.intro⟩, True.intro⟩, step180619⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160389 : Forces 14 118 15 [1,7,6,0,11,4,0,10,12,9,0,2,3] [] Required := by
  refine advance 4 6 ?_ step173550
  decide +kernel

theorem step132267 : Forces 14 118 14 [1,7,6,0,11,4,0,10,12,9,0,2,3] [] Required := by
  refine advance 0 3 ?_ step160389
  decide +kernel

theorem step85412 : Forces 14 118 13 [1,7,6,0,11,4,0,10,12,9,0,2,3] [] Required := by
  refine advance 1 3 ?_ step132267
  decide +kernel

theorem step85413 : Forces 14 118 13 [1,7,6,0,11,4,0,10,0,9,12,2,3] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step46880 : Forces 14 118 12 [1,7,6,0,11,4,0,10,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step85409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85410⟩, True.intro⟩, True.intro⟩, step85411⟩, True.intro⟩, step85412⟩, True.intro⟩, step85413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85414 : Forces 14 118 13 [1,7,6,0,0,4,11,10,0,9,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step85415 : Forces 14 118 13 [1,7,6,12,0,4,11,10,0,9,0,2,3] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step85416 : Forces 14 118 13 [1,7,6,0,12,4,11,10,0,9,0,2,3] [] Required := by
  refine priced 10002 [(1333,p 0x6cd5a8a94940949c68a41842082102),(334,p 0xd9ab5152928122106),(2000,p 0x4a52)] ?_
  decide +kernel

theorem step85417 : Forces 14 118 13 [1,7,6,0,0,4,11,10,12,9,0,2,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step85418 : Forces 14 118 13 [1,7,6,0,0,4,11,10,0,9,12,2,3] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step46881 : Forces 14 118 12 [1,7,6,0,0,4,11,10,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step85414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85415⟩, step85416⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85417⟩, True.intro⟩, step85418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85419 : Forces 14 118 13 [1,7,6,0,0,4,0,10,11,9,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step85420 : Forces 14 118 13 [1,7,6,12,0,4,0,10,11,9,0,2,3] [] Required := by
  refine priced 10000 [(435,p 0x1b356a1ab48c5a0a9473111ca40c51862883142),(869,p 0xd9ab51320e61e3148)] ?_
  decide +kernel

theorem step85421 : Forces 14 118 13 [1,7,6,0,12,4,0,10,11,9,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(370,p 0x6ad63c73982108),(370,p 0x39ce)] ?_
  decide +kernel

theorem step173551 : Forces 14 118 16 [1,7,6,0,0,4,12,10,11,9,0,2,3] [15] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step173552 : Forces 14 118 16 [1,7,6,15,0,4,12,10,11,9,0,2,3] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step184866 : Forces 14 118 18 [1,7,6,0,15,4,12,10,11,9,0,2,3] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184867 : Forces 14 118 18 [1,7,6,17,15,4,12,10,11,9,0,2,3] [] Required := by
  refine collision 1 4 7 10 30 ?_
  decide +kernel

theorem step184868 : Forces 14 118 18 [1,7,6,0,15,4,12,10,11,9,17,2,3] [] Required := by
  refine collision 6 8 10 13 22 ?_
  decide +kernel

theorem step180621 : Forces 14 118 17 [1,7,6,0,15,4,12,10,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step184866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184867⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173553 : Forces 14 118 16 [1,7,6,0,15,4,12,10,11,9,0,2,3] [] Required := by
  refine advance 5 7 ?_ step180621
  decide +kernel

theorem step173554 : Forces 14 118 16 [1,7,6,0,0,4,12,10,11,9,15,2,3] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step160390 : Forces 14 118 15 [1,7,6,0,0,4,12,10,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step173551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173552⟩, step173553⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132268 : Forces 14 118 14 [1,7,6,0,0,4,12,10,11,9,0,2,3] [] Required := by
  refine advance 0 3 ?_ step160390
  decide +kernel

theorem step85422 : Forces 14 118 13 [1,7,6,0,0,4,12,10,11,9,0,2,3] [] Required := by
  refine advance 1 3 ?_ step132268
  decide +kernel

theorem step85423 : Forces 14 118 13 [1,7,6,0,0,4,0,10,11,9,12,2,3] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step46882 : Forces 14 118 12 [1,7,6,0,0,4,0,10,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step85419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85420⟩, step85421⟩, True.intro⟩, step85422⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46883 : Forces 14 118 12 [1,7,6,0,0,4,0,10,0,9,11,2,3] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step25257 : Forces 14 118 11 [1,7,6,0,0,4,0,10,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step46878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46879⟩, step46880⟩, True.intro⟩, step46881⟩, True.intro⟩, step46882⟩, True.intro⟩, step46883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46884 : Forces 14 118 12 [1,7,6,0,0,4,0,0,10,9,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e62278c41852082902),(2,p 0x366ad455320e61e68841842082102),(2,p 0x6ad64d11ce61a2108)] ?_
  decide +kernel

theorem step46885 : Forces 14 118 12 [1,7,6,11,0,4,0,0,10,9,0,2,3] [] Required := by
  refine priced 10003 [(215,p 0x366ad435692aa9473111ca40e51862883142),(323,p 0x366ad435692a992730f18a40c51862883142),(1720,p 0x1ab593447398314a)] ?_
  decide +kernel

theorem step46886 : Forces 14 118 12 [1,7,6,0,11,4,0,0,10,9,0,2,3] [] Required := by
  refine priced 9999 [(714,p 0x366ad4356932a94730939478c41862083102),(715,p 0x1ab5913c73982108)] ?_
  decide +kernel

theorem step85424 : Forces 14 118 13 [1,7,6,0,0,4,11,0,10,9,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step85425 : Forces 14 118 13 [1,7,6,12,0,4,11,0,10,9,0,2,3] [] Required := by
  refine priced 33 [(1,p 0x1b356a1ab49529071483111ca40c51862883142),(3,p 0x1b356a2a4a0e21061e3148),(1,p 0x1b356a2a420e21061e3148)] ?_
  decide +kernel

theorem step85426 : Forces 14 118 13 [1,7,6,0,12,4,11,0,10,9,0,2,3] [] Required := by
  refine priced 9998 [(588,p 0x1b356a1ab495290714830941478c41862083102),(2353,p 0x18b5884202108),(1177,p 0x4210)] ?_
  decide +kernel

theorem step85427 : Forces 14 118 13 [1,7,6,0,0,4,11,12,10,9,0,2,3] [] Required := by
  refine priced 10000 [(3333,p 0xd5ac6922106),(3334,p 0x162108)] ?_
  decide +kernel

theorem step85428 : Forces 14 118 13 [1,7,6,0,0,4,11,0,10,9,12,2,3] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step46887 : Forces 14 118 12 [1,7,6,0,0,4,11,0,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step85424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85425⟩, step85426⟩, True.intro⟩, True.intro⟩, step85427⟩, True.intro⟩, True.intro⟩, step85428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85429 : Forces 14 118 13 [1,7,6,0,0,4,0,11,10,9,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step85430 : Forces 14 118 13 [1,7,6,12,0,4,0,11,10,9,0,2,3] [] Required := by
  refine priced 10000 [(435,p 0x1b356a1ab48c5a0a9473111ca40c51862883142),(869,p 0xd9ab51320e61e3148)] ?_
  decide +kernel

theorem step85431 : Forces 14 118 13 [1,7,6,0,12,4,0,11,10,9,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(370,p 0x6ad63c73982108),(370,p 0x39ce)] ?_
  decide +kernel

theorem step173555 : Forces 14 118 16 [1,7,6,0,0,4,12,11,10,9,0,2,3] [15] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step173556 : Forces 14 118 16 [1,7,6,15,0,4,12,11,10,9,0,2,3] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step173557 : Forces 14 118 16 [1,7,6,0,15,4,12,11,10,9,0,2,3] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step173558 : Forces 14 118 16 [1,7,6,0,0,4,12,11,10,9,15,2,3] [] Required := by
  refine priced 58 [(4,p 0x2278c41852082902),(2,p 0x1e68841842082102),(2,p 0x1a2108)] ?_
  decide +kernel

theorem step160391 : Forces 14 118 15 [1,7,6,0,0,4,12,11,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step173555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173556⟩, step173557⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132269 : Forces 14 118 14 [1,7,6,0,0,4,12,11,10,9,0,2,3] [] Required := by
  refine advance 0 3 ?_ step160391
  decide +kernel

theorem step85432 : Forces 14 118 13 [1,7,6,0,0,4,12,11,10,9,0,2,3] [] Required := by
  refine advance 1 3 ?_ step132269
  decide +kernel

theorem step85433 : Forces 14 118 13 [1,7,6,0,0,4,0,11,10,9,12,2,3] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step46888 : Forces 14 118 12 [1,7,6,0,0,4,0,11,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step85429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85430⟩, step85431⟩, True.intro⟩, step85432⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46889 : Forces 14 118 12 [1,7,6,0,0,4,0,0,10,9,11,2,3] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step25258 : Forces 14 118 11 [1,7,6,0,0,4,0,0,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step46884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46885⟩, step46886⟩, True.intro⟩, step46887⟩, step46888⟩, True.intro⟩, True.intro⟩, step46889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25259 : Forces 14 118 11 [1,7,6,0,0,4,0,0,0,9,10,2,3] [] Required := by
  refine priced 10002 [(30,p 0x1b6d528e62678e41862083102),(31,p 0x1b5d528e62678e41862083102),(427,p 0x1b55524e62268c41852082902),(183,p 0x1955324e62268c41852082902),(183,p 0x1555320e62258a41842082102),(122,p 0x1555320e61e58a41842082102),(609,p 0x5534473986922106),(61,p 0x1344739c294a)] ?_
  decide +kernel

theorem step13311 : Forces 14 118 10 [1,7,6,0,0,4,0,0,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step25253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25254⟩, step25255⟩, True.intro⟩, step25256⟩, step25257⟩, step25258⟩, True.intro⟩, step25259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13312 : Forces 14 118 10 [1,7,6,0,0,4,0,0,0,0,9,2,3] [] Required := by
  refine collision 0 3 10 13 14 ?_
  decide +kernel

theorem step6297 : Forces 14 118 9 [1,7,6,0,0,4,0,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step13305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step13306⟩, step13307⟩, True.intro⟩, step13308⟩, step13309⟩, step13310⟩, step13311⟩, step13312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2694 : Forces 14 118 8 [1,7,6,0,0,4,0,0,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step6297
  decide +kernel

theorem step2695 : Forces 14 118 8 [1,0,6,7,0,4,0,0,0,0,0,2,3] [] Required := by
  refine priced 10001 [(481,p 0x1b6db5d524e622394818a3162882),(288,p 0x1b6d555320e61e314814a3122082),(385,p 0xdb6aaa990730f18a4122082),(288,p 0xdaaaa688e730d14a4122082),(96,p 0x36aa69a239cc18a50e1882)] ?_
  decide +kernel

theorem step2696 : Forces 14 118 8 [1,0,6,0,7,4,0,0,0,0,0,2,3] [] Required := by
  refine priced 10000 [(269,p 0x1b6db6d528e61272911c831a3082),(337,p 0x1b6db65524e612728f1c831a3082),(17,p 0x1b6d955320e610728d1883162882),(17,p 0x1b6d54d120e610728b14830e1882),(252,p 0x1b6d54d120e60e728b14830e1882),(657,p 0x6554d11ce70e1882),(50,p 0x14a5111ce70a1082)] ?_
  decide +kernel

theorem step2697 : Forces 14 118 8 [1,0,6,0,0,4,7,0,0,0,0,2,3] [] Required := by
  refine priced 10000 [(503,p 0x1b6db54a41c520c44f1c83162882),(67,p 0x1b6db54a41c4a0c44f1883122082),(336,p 0x1b6d54c941c420c3cb1083122082),(336,p 0x1b5d54c841c420c3c910830e1882),(335,p 0xdaaaa6420e34910830e1882),(168,p 0xdaaaa2420e34910830e1882),(101,p 0x1525290a1082)] ?_
  decide +kernel

theorem step6298 : Forces 14 118 9 [1,0,6,0,0,4,0,7,0,0,0,2,3] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a49cc44f1883162882),(2,p 0x1b6d529282641cc3cd1083122082),(2,p 0x6d54c94a088e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step25260 : Forces 14 118 11 [1,8,6,0,0,4,0,7,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e62278c41852082902),(2,p 0xdb6a94941320e61e68841842082102),(2,p 0xdaa99294111ce61a2108)] ?_
  decide +kernel

theorem step25261 : Forces 14 118 11 [1,8,6,10,0,4,0,7,0,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1b6d529282641cc3c62902946)] ?_
  decide +kernel

theorem step25262 : Forces 14 118 11 [1,8,6,0,10,4,0,7,0,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step25263 : Forces 14 118 11 [1,8,6,0,0,4,10,7,0,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step25264 : Forces 14 118 11 [1,8,6,0,0,4,0,7,10,0,0,2,3] [] Required := by
  refine priced 9999 [(588,p 0x6db354918a41528e62278c41862083102),(1177,p 0xdaa52924473986922106)] ?_
  decide +kernel

theorem step46890 : Forces 14 118 12 [1,8,6,0,0,4,0,7,0,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step46891 : Forces 14 118 12 [1,8,6,11,0,4,0,7,0,10,0,2,3] [] Required := by
  refine priced 10000 [(435,p 0x366ad46cc4a0a9473111ca40c51862883142),(869,p 0x6cd5a8a94941320e61e3148)] ?_
  decide +kernel

theorem step46892 : Forces 14 118 12 [1,8,6,0,11,4,0,7,0,10,0,2,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step46893 : Forces 14 118 12 [1,8,6,0,0,4,11,7,0,10,0,2,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step46894 : Forces 14 118 12 [1,8,6,0,0,4,0,7,11,10,0,2,3] [] Required := by
  refine priced 9998 [(571,p 0x366ad435691ab41528e62678c41862083102),(286,p 0xd9ab51320e61a58841842082102),(286,p 0x6ad64473986922106),(286,p 0x62d64473986922106)] ?_
  decide +kernel

theorem step46895 : Forces 14 118 12 [1,8,6,0,0,4,0,7,0,10,11,2,3] [] Required := by
  refine priced 10000 [(769,p 0xa94941320e61e68841842082102),(769,p 0x2a4a504473986962106),(770,p 0x2a4a503c73986962106),(769,p 0x992940f1ce61a2108)] ?_
  decide +kernel

theorem step25265 : Forces 14 118 11 [1,8,6,0,0,4,0,7,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step46890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46891⟩, step46892⟩, True.intro⟩, step46893⟩, True.intro⟩, step46894⟩, True.intro⟩, step46895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25266 : Forces 14 118 11 [1,8,6,0,0,4,0,7,0,0,10,2,3] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step13313 : Forces 14 118 10 [1,8,6,0,0,4,0,7,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step25260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25261⟩, step25262⟩, True.intro⟩, step25263⟩, True.intro⟩, step25264⟩, step25265⟩, step25266⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6299 : Forces 14 118 9 [1,8,6,0,0,4,0,7,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step13313
  decide +kernel

theorem step6300 : Forces 14 118 9 [1,0,6,8,0,4,0,7,0,0,0,2,3] [] Required := by
  refine priced 10001 [(581,p 0xdb6d96941524e622394818a3162882),(466,p 0x6db54a4a0990730f18a4122082),(348,p 0x6d55494a088e730d14a4122082),(117,p 0x1b55325282239cc18a50e1882)] ?_
  decide +kernel

theorem step6301 : Forces 14 118 9 [1,0,6,0,8,4,0,7,0,0,0,2,3] [] Required := by
  refine priced 10002 [(395,p 0xdb6d9a941528e612728f1c831a3082),(526,p 0xdb6b94941320e610728d1883122082),(263,p 0x1b55325282239cc10840e1882),(395,p 0xcaa4a521ce70e1882),(132,p 0x294a0a1082)] ?_
  decide +kernel

theorem step6302 : Forces 14 118 9 [1,0,6,0,0,4,8,7,0,0,0,2,3] [] Required := by
  refine priced 10001 [(263,p 0xdb6c94940a49c524c44d1883122082),(790,p 0xdb6a94940949c4a4c44d1483122082),(263,p 0x6db54a4a04a4e3cd1083122082),(263,p 0x36aaa4a5034910830e1882),(263,p 0xdaa992940d10840e1882)] ?_
  decide +kernel

theorem step6303 : Forces 14 118 9 [1,0,6,0,0,4,0,7,8,0,0,2,3] [] Required := by
  refine priced 10000 [(259,p 0xdb66a9235482a51cc4d11c831a3082),(207,p 0xdb66a9235482a49cc44f18831a3082),(104,p 0xdb6629229482649cc3cd1883122082),(78,p 0xdb2529229482641cc34b1483122082),(1062,p 0x6d529492239cc34910830e1882)] ?_
  decide +kernel

theorem step13314 : Forces 14 118 10 [1,0,6,0,0,4,0,7,0,8,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f1883162882),(2,p 0xd9ab51529282641cc3cd1083122082),(2,p 0x6ad64c94a088e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step46896 : Forces 14 118 12 [1,9,6,0,0,4,0,7,0,8,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step46897 : Forces 14 118 12 [1,9,6,11,0,4,0,7,0,8,0,2,3] [] Required := by
  refine priced 10000 [(435,p 0x366ad46cc4a0a9473111ca40c51862883142),(869,p 0x6cd5a8a94941320e61e3148)] ?_
  decide +kernel

theorem step46898 : Forces 14 118 12 [1,9,6,0,11,4,0,7,0,8,0,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step46899 : Forces 14 118 12 [1,9,6,0,0,4,11,7,0,8,0,2,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step46900 : Forces 14 118 12 [1,9,6,0,0,4,0,7,11,8,0,2,3] [] Required := by
  refine priced 9998 [(571,p 0x366ad435691ab41528e62678c41862083102),(286,p 0xd9ab51320e61a58841842082102),(286,p 0x6ad64473986922106),(286,p 0x62d64473986922106)] ?_
  decide +kernel

theorem step46901 : Forces 14 118 12 [1,9,6,0,0,4,0,7,0,8,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step25267 : Forces 14 118 11 [1,9,6,0,0,4,0,7,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step46896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46897⟩, step46898⟩, True.intro⟩, step46899⟩, True.intro⟩, step46900⟩, True.intro⟩, step46901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13315 : Forces 14 118 10 [1,9,6,0,0,4,0,7,0,8,0,2,3] [] Required := by
  refine advance 0 2 ?_ step25267
  decide +kernel

theorem step13316 : Forces 14 118 10 [1,0,6,9,0,4,0,7,0,8,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8d96941524e622394818a3162882),(1,p 0x366ad454a4a0990730f18a4122082)] ?_
  decide +kernel

theorem step13317 : Forces 14 118 10 [1,0,6,0,9,4,0,7,0,8,0,2,3] [] Required := by
  refine priced 10005 [(455,p 0x6cd5a8d9a941528e612728f1c831a3082),(404,p 0x6cd5a8a94941320e610728d1483122082),(101,p 0x6cd5a8a94941120e60e728b10830e1882),(252,p 0x366ad45494a088e730910830e1882)] ?_
  decide +kernel

theorem step13318 : Forces 14 118 10 [1,0,6,0,0,4,9,7,0,8,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c4a4c44d1483122082),(278,p 0x366ad454a4a04a4e44d1083122082),(278,p 0x366ad454a4a04a4e3cd1083122082),(278,p 0x366ad454a4a04a4e3cb10830e1882)] ?_
  decide +kernel

theorem step13319 : Forces 14 118 10 [1,0,6,0,0,4,0,7,9,8,0,2,3] [] Required := by
  refine priced 10001 [(333,p 0x6cd5a86ad22d682a51cc44f1883162882),(334,p 0x6cd5a86ad22d682a49cc44f1883162882),(333,p 0x6cd5a86ad22d682a49cc44d1883122082)] ?_
  decide +kernel

theorem step13320 : Forces 14 118 10 [1,0,6,0,0,4,0,7,0,8,9,2,3] [] Required := by
  refine priced 58 [(4,p 0x1b2d282a49cc44f1883162882),(2,p 0x1529282641cc3cd1083122082),(2,p 0x4c94a088e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step6304 : Forces 14 118 9 [1,0,6,0,0,4,0,7,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step13314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step13315⟩, True.intro⟩, step13316⟩, step13317⟩, True.intro⟩, step13318⟩, True.intro⟩, step13319⟩, True.intro⟩, step13320⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6305 : Forces 14 118 9 [1,0,6,0,0,4,0,7,0,0,8,2,3] [] Required := by
  refine priced 10000 [(313,p 0x6db2d282649cc44d1883162882),(244,p 0x6d929282649cc44d1883122082),(190,p 0x6d929282649cc3cd1883122082),(245,p 0x6d729282641cc3cd1883122082),(81,p 0x6d525282641cc34d1483122082),(136,p 0x6d525282241cc34910830e1882),(598,p 0x154c94a088e730d10840e1882)] ?_
  decide +kernel

theorem step2698 : Forces 14 118 8 [1,0,6,0,0,4,0,7,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step6298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6299⟩, True.intro⟩, step6300⟩, step6301⟩, True.intro⟩, step6302⟩, True.intro⟩, step6303⟩, step6304⟩, step6305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2699 : Forces 14 118 8 [1,0,6,0,0,4,0,0,7,0,0,2,3] [] Required := by
  refine priced 50 [(1,p 0x1b6cd524daa51cc4cf1c831a3082),(1,p 0x1b6cd524baa51cc4cf1c831a3082),(2,p 0x1b6cc524aa649cc3cd1483122082),(2,p 0x1b54a5249a239cc34910830e1882),(2,p 0x1b54a52499e39cc34910830e1882)] ?_
  decide +kernel

end Pure14L118
