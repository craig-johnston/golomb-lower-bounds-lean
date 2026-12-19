import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step2688 : Forces 14 118 8 [1,0,0,0,4,0,7,0,0,6,0,2,3] [] Required := by
  refine priced 10001 [(496,p 0x1b356a36b94839320c51e6962882),(213,p 0x1b356a36a94839320c51e6962882),(71,p 0x1b356a32a94839120c51a5962882),(284,p 0x1b356a2aa92839120c51658e1882),(142,p 0x1b356a2a99083911cc51648e1882),(283,p 0x38a1082)] ?_
  decide +kernel

theorem step2689 : Forces 14 118 8 [1,0,0,0,4,0,0,7,0,6,0,2,3] [] Required := by
  refine priced 9997 [(588,p 0x1b356a36625055320c51e6962882),(294,p 0x1b356a2a52504d120c51a5922082),(294,p 0x1b356a2a52504d120c51a58e1882),(589,p 0x38a1082)] ?_
  decide +kernel

theorem step2690 : Forces 14 118 8 [1,0,0,0,4,0,0,0,7,6,0,2,3] [] Required := by
  refine priced 10004 [(145,p 0x1b356a1ab49b55524c51e6962882),(578,p 0x1b356a1ab49755320c51e6962882),(144,p 0x1b356a1ab49755320c51a6962882),(116,p 0x1b356a1ab4954d11cc5164922082),(29,p 0x4cf1cc61238e1882),(433,p 0x3c631838a1082)] ?_
  decide +kernel

theorem step2691 : Forces 14 118 8 [1,0,0,0,4,0,0,0,0,6,7,2,3] [] Required := by
  refine priced 58 [(4,p 0x6d755320c51e6962882),(2,p 0x5554d11cc51a4922082),(2,p 0x4d344f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step1399 : Forces 14 118 7 [1,0,0,0,4,0,0,0,0,0,6,2,3] [] Required := by
  refine priced 10000 [(833,p 0x1b6d74d320c51e5962882),(834,p 0x174d344f18c51638e1882)] ?_
  decide +kernel

theorem step1400 : Forces 14 118 7 [1,0,0,0,0,4,0,0,0,0,0,2,3] [6] Required := by
  refine priced 58 [(4,p 0x6db6d754939889e6962882),(2,p 0x6db5554c839879a4922082),(2,p 0x6d54d344739869238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step6288 : Forces 14 118 9 [1,6,0,0,0,4,0,0,0,0,0,2,3] [8] Required := by
  refine priced 58 [(4,p 0x36db6baa49cc44f34518828c2),(2,p 0x36daaaa641cc3cd24418820c2),(2,p 0x36aa69a239cc3491c318818c2)] ?_
  decide +kernel

theorem step13249 : Forces 14 118 10 [1,6,8,0,0,4,0,0,0,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5d524e62278c41852082902),(2,p 0x1b6d555320e61e68841842082102),(2,p 0x1b5534d11ce61a2108)] ?_
  decide +kernel

theorem step13250 : Forces 14 118 10 [1,6,8,9,0,4,0,0,0,0,0,2,3] [] Required := by
  refine priced 10000 [(196,p 0xdb6daaa9273111ca40e51862883142),(327,p 0x36daaaa641cc3c62902946),(588,p 0x1b6d555320e61e3148),(327,p 0x1b6d555120e61a3148),(261,p 0x1b5554d120e61a3148),(66,p 0xaa64210)] ?_
  decide +kernel

theorem step24987 : Forces 14 118 11 [1,6,8,0,9,4,0,0,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6daea92730839478c41852082902),(2,p 0xdb6aaa990730739468841842082102),(2,p 0x6d54d34473982108)] ?_
  decide +kernel

theorem step24988 : Forces 14 118 11 [1,6,8,10,9,4,0,0,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xdb6daea92730839439c8),(2,p 0x6db5554c839839ca),(2,p 0x36aa69a239cc)] ?_
  decide +kernel

theorem step24989 : Forces 14 118 11 [1,6,8,0,9,4,10,0,0,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step46370 : Forces 14 118 12 [1,6,8,0,9,4,0,10,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step46371 : Forces 14 118 12 [1,6,8,11,9,4,0,10,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step46372 : Forces 14 118 12 [1,6,8,0,9,4,11,10,0,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step46373 : Forces 14 118 12 [1,6,8,0,9,4,0,10,11,0,0,2,3] [] Required := by
  refine priced 10004 [(690,p 0x36d9aa48b520a92730939478c41862083102),(1034,p 0xdaa52923c73982108),(173,p 0x294a1e39cc)] ?_
  decide +kernel

theorem step84931 : Forces 14 118 13 [1,6,8,0,9,4,0,10,0,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step84932 : Forces 14 118 13 [1,6,8,12,9,4,0,10,0,11,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step84933 : Forces 14 118 13 [1,6,8,0,9,4,12,10,0,11,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x6cd5a8a94940949c68a41852082902),(3,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step180562 : Forces 14 118 17 [1,6,8,0,9,4,0,10,12,11,0,2,3] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step180563 : Forces 14 118 17 [1,6,8,16,9,4,0,10,12,11,0,2,3] [] Required := by
  refine collision 2 5 7 10 33 ?_
  decide +kernel

theorem step184848 : Forces 14 118 18 [1,6,8,0,9,4,16,10,12,11,0,2,3] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184849 : Forces 14 118 18 [1,6,8,17,9,4,16,10,12,11,0,2,3] [] Required := by
  refine collision 2 6 6 9 38 ?_
  decide +kernel

theorem step184850 : Forces 14 118 18 [1,6,8,0,9,4,16,10,12,11,17,2,3] [] Required := by
  refine collision 7 9 10 13 22 ?_
  decide +kernel

theorem step180564 : Forces 14 118 17 [1,6,8,0,9,4,16,10,12,11,0,2,3] [] Required := by
  refine splitGap ?_ step184848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184849⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184850⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180565 : Forces 14 118 17 [1,6,8,0,9,4,0,10,12,11,16,2,3] [] Required := by
  refine priced 10003 [(741,p 0xa92730939478c41862083102),(370,p 0x739c2108)] ?_
  decide +kernel

theorem step173481 : Forces 14 118 16 [1,6,8,0,9,4,0,10,12,11,0,2,3] [] Required := by
  refine splitGap ?_ step180562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180563⟩, True.intro⟩, True.intro⟩, step180564⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160220 : Forces 14 118 15 [1,6,8,0,9,4,0,10,12,11,0,2,3] [] Required := by
  refine advance 0 3 ?_ step173481
  decide +kernel

theorem step132027 : Forces 14 118 14 [1,6,8,0,9,4,0,10,12,11,0,2,3] [] Required := by
  refine advance 1 3 ?_ step160220
  decide +kernel

theorem step84934 : Forces 14 118 13 [1,6,8,0,9,4,0,10,12,11,0,2,3] [] Required := by
  refine advance 4 6 ?_ step132027
  decide +kernel

theorem step84935 : Forces 14 118 13 [1,6,8,0,9,4,0,10,0,11,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step46374 : Forces 14 118 12 [1,6,8,0,9,4,0,10,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step84931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84932⟩, True.intro⟩, True.intro⟩, step84933⟩, True.intro⟩, step84934⟩, True.intro⟩, step84935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46375 : Forces 14 118 12 [1,6,8,0,9,4,0,10,0,0,11,2,3] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step24990 : Forces 14 118 11 [1,6,8,0,9,4,0,10,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step46370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46371⟩, True.intro⟩, True.intro⟩, step46372⟩, True.intro⟩, step46373⟩, step46374⟩, step46375⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24991 : Forces 14 118 11 [1,6,8,0,9,4,0,0,10,0,0,2,3] [] Required := by
  refine priced 10002 [(176,p 0x6db354936a94730939478e41862083102),(176,p 0x6db35492ea94730939478e41862083102),(177,p 0x6db35492ea94730939478c41862083102),(132,p 0x6db35492a992730839478c41862083102),(1057,p 0x36a94a4933c73982108)] ?_
  decide +kernel

theorem step24992 : Forces 14 118 11 [1,6,8,0,9,4,0,0,0,10,0,2,3] [] Required := by
  refine priced 9998 [(769,p 0x6cd5a8daa992730839478c41862083102),(3077,p 0xb5ac9a239ce)] ?_
  decide +kernel

theorem step24993 : Forces 14 118 11 [1,6,8,0,9,4,0,0,0,0,10,2,3] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step13251 : Forces 14 118 10 [1,6,8,0,9,4,0,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step24987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24988⟩, True.intro⟩, True.intro⟩, step24989⟩, step24990⟩, step24991⟩, step24992⟩, step24993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24994 : Forces 14 118 11 [1,6,8,0,0,4,9,0,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e25062278c41852082902),(2,p 0xdb6aaa4a0e21061e68841842082102),(2,p 0x6d54d321071a2108)] ?_
  decide +kernel

theorem step24995 : Forces 14 118 11 [1,6,8,10,0,4,9,0,0,0,0,2,3] [] Required := by
  refine priced 10004 [(267,p 0x6db6d529071283111ca40e51862883142),(1200,p 0xdb6aaa4a0e21061e3148),(133,p 0x1b5534c841c314a)] ?_
  decide +kernel

theorem step24996 : Forces 14 118 11 [1,6,8,0,10,4,9,0,0,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step24997 : Forces 14 118 11 [1,6,8,0,0,4,9,10,0,0,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x6db54a4a04a4e25262268a41842082102),(1,p 0x6d55494a06922106)] ?_
  decide +kernel

theorem step46376 : Forces 14 118 12 [1,6,8,0,0,4,9,0,10,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step46377 : Forces 14 118 12 [1,6,8,11,0,4,9,0,10,0,0,2,3] [] Required := by
  refine priced 5 [(1,p 0x6d92949264a0e21061e3148)] ?_
  decide +kernel

theorem step46378 : Forces 14 118 12 [1,6,8,0,11,4,9,0,10,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step46379 : Forces 14 118 12 [1,6,8,0,0,4,9,11,10,0,0,2,3] [] Required := by
  refine priced 10000 [(1333,p 0xdb6529229481e68841842082102),(667,p 0x1b54a5247922106),(667,p 0x294a1a2108)] ?_
  decide +kernel

theorem step84936 : Forces 14 118 13 [1,6,8,0,0,4,9,0,10,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step84937 : Forces 14 118 13 [1,6,8,12,0,4,9,0,10,11,0,2,3] [] Required := by
  refine priced 10004 [(417,p 0x1b356a1ab49529071483111ca40e51862883142),(2083,p 0x1ab588420314a),(3750,p 0x4210)] ?_
  decide +kernel

theorem step84938 : Forces 14 118 13 [1,6,8,0,12,4,9,0,10,11,0,2,3] [] Required := by
  refine priced 33 [(2,p 0x1b356a1ab495290714830941478e41862083102),(3,p 0x6ad64c841c2108),(2,p 0x1ab5884202108)] ?_
  decide +kernel

theorem step84939 : Forces 14 118 13 [1,6,8,0,0,4,9,12,10,11,0,2,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step84940 : Forces 14 118 13 [1,6,8,0,0,4,9,0,10,11,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step46380 : Forces 14 118 12 [1,6,8,0,0,4,9,0,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step84936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84937⟩, step84938⟩, True.intro⟩, True.intro⟩, step84939⟩, True.intro⟩, True.intro⟩, step84940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46381 : Forces 14 118 12 [1,6,8,0,0,4,9,0,10,0,11,2,3] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step24998 : Forces 14 118 11 [1,6,8,0,0,4,9,0,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step46376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46377⟩, step46378⟩, True.intro⟩, True.intro⟩, step46379⟩, True.intro⟩, step46380⟩, step46381⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46382 : Forces 14 118 12 [1,6,8,0,0,4,9,0,0,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step46383 : Forces 14 118 12 [1,6,8,11,0,4,9,0,0,10,0,2,3] [] Required := by
  refine priced 4998 [(128,p 0x366ad46d529071283111ca40e51862883142),(641,p 0x6cd5a8aaa4a0e21061e3148)] ?_
  decide +kernel

theorem step46384 : Forces 14 118 12 [1,6,8,0,11,4,9,0,0,10,0,2,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step46385 : Forces 14 118 12 [1,6,8,0,0,4,9,11,0,10,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x1b356a2a525025271e68841842082102),(1,p 0x6ad65494a07922106),(1,p 0x2529162108)] ?_
  decide +kernel

theorem step84941 : Forces 14 118 13 [1,6,8,0,0,4,9,0,11,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step84942 : Forces 14 118 13 [1,6,8,12,0,4,9,0,11,10,0,2,3] [] Required := by
  refine priced 10004 [(417,p 0x1b356a1ab49529071483111ca40e51862883142),(2083,p 0x1ab588420314a),(3750,p 0x4210)] ?_
  decide +kernel

theorem step84943 : Forces 14 118 13 [1,6,8,0,12,4,9,0,11,10,0,2,3] [] Required := by
  refine priced 10000 [(3333,p 0x1ab5884202108),(6667,p 0x84202108)] ?_
  decide +kernel

theorem step84944 : Forces 14 118 13 [1,6,8,0,0,4,9,12,11,10,0,2,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step84945 : Forces 14 118 13 [1,6,8,0,0,4,9,0,11,10,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step46386 : Forces 14 118 12 [1,6,8,0,0,4,9,0,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step84941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84942⟩, step84943⟩, True.intro⟩, True.intro⟩, step84944⟩, True.intro⟩, True.intro⟩, step84945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46387 : Forces 14 118 12 [1,6,8,0,0,4,9,0,0,10,11,2,3] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step24999 : Forces 14 118 11 [1,6,8,0,0,4,9,0,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step46382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46383⟩, step46384⟩, True.intro⟩, True.intro⟩, step46385⟩, step46386⟩, True.intro⟩, step46387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25000 : Forces 14 118 11 [1,6,8,0,0,4,9,0,0,0,10,2,3] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step13252 : Forces 14 118 10 [1,6,8,0,0,4,9,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step24994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24995⟩, step24996⟩, True.intro⟩, True.intro⟩, step24997⟩, step24998⟩, step24999⟩, step25000⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25001 : Forces 14 118 11 [1,6,8,0,0,4,0,9,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e62278c41852082902),(2,p 0xdb6a94941320e61e68841842082102),(2,p 0xdaa99294111ce61a2108)] ?_
  decide +kernel

theorem step25002 : Forces 14 118 11 [1,6,8,10,0,4,0,9,0,0,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x1b6d529282641cc3c62902946),(666,p 0xdb6a94941320e61e3148),(667,p 0xdaaa9294111ce61a3148)] ?_
  decide +kernel

theorem step25003 : Forces 14 118 11 [1,6,8,0,10,4,0,9,0,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step25004 : Forces 14 118 11 [1,6,8,0,0,4,10,9,0,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step46388 : Forces 14 118 12 [1,6,8,0,0,4,0,9,10,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step46389 : Forces 14 118 12 [1,6,8,11,0,4,0,9,10,0,0,2,3] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step46390 : Forces 14 118 12 [1,6,8,0,11,4,0,9,10,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step46391 : Forces 14 118 12 [1,6,8,0,0,4,11,9,10,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step84946 : Forces 14 118 13 [1,6,8,0,0,4,0,9,10,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step132028 : Forces 14 118 14 [1,6,8,12,0,4,0,9,10,11,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step132029 : Forces 14 118 14 [1,6,8,12,13,4,0,9,10,11,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step132030 : Forces 14 118 14 [1,6,8,12,0,4,13,9,10,11,0,2,3] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step132031 : Forces 14 118 14 [1,6,8,12,0,4,0,9,10,11,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step84947 : Forces 14 118 13 [1,6,8,12,0,4,0,9,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step132028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132029⟩, True.intro⟩, step132030⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84948 : Forces 14 118 13 [1,6,8,0,12,4,0,9,10,11,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(370,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step84949 : Forces 14 118 13 [1,6,8,0,0,4,12,9,10,11,0,2,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step84950 : Forces 14 118 13 [1,6,8,0,0,4,0,9,10,11,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step46392 : Forces 14 118 12 [1,6,8,0,0,4,0,9,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step84946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84947⟩, step84948⟩, True.intro⟩, step84949⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46393 : Forces 14 118 12 [1,6,8,0,0,4,0,9,10,0,11,2,3] [] Required := by
  refine priced 10000 [(1111,p 0x1b294914a4111ce61a58841842082102),(1667,p 0x14a5111ce61a2108),(1666,p 0x52941ce71a2108)] ?_
  decide +kernel

theorem step25005 : Forces 14 118 11 [1,6,8,0,0,4,0,9,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step46388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46389⟩, step46390⟩, True.intro⟩, step46391⟩, True.intro⟩, True.intro⟩, step46392⟩, step46393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46394 : Forces 14 118 12 [1,6,8,0,0,4,0,9,0,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step46395 : Forces 14 118 12 [1,6,8,11,0,4,0,9,0,10,0,2,3] [] Required := by
  refine priced 10002 [(222,p 0x366ad46ca4a0a9273111ca40c51862883142),(222,p 0xd9ab51529282641cc3c62903146),(889,p 0x6cd5a8a94941320e61e3148),(223,p 0x6cd5a8a94941120e61e3148)] ?_
  decide +kernel

theorem step46396 : Forces 14 118 12 [1,6,8,0,11,4,0,9,0,10,0,2,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step46397 : Forces 14 118 12 [1,6,8,0,0,4,11,9,0,10,0,2,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step84951 : Forces 14 118 13 [1,6,8,0,0,4,0,9,11,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step84952 : Forces 14 118 13 [1,6,8,12,0,4,0,9,11,10,0,2,3] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step132032 : Forces 14 118 14 [1,6,8,0,12,4,0,9,11,10,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step132033 : Forces 14 118 14 [1,6,8,13,12,4,0,9,11,10,0,2,3] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step132034 : Forces 14 118 14 [1,6,8,0,12,4,13,9,11,10,0,2,3] [] Required := by
  refine priced 10004 [(667,p 0x1b356a1ab48c5a078c41862083102),(1333,p 0xc5ac2108)] ?_
  decide +kernel

theorem step132035 : Forces 14 118 14 [1,6,8,0,12,4,0,9,11,10,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step84953 : Forces 14 118 13 [1,6,8,0,12,4,0,9,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step132032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132033⟩, True.intro⟩, True.intro⟩, step132034⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132035⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84954 : Forces 14 118 13 [1,6,8,0,0,4,12,9,11,10,0,2,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step84955 : Forces 14 118 13 [1,6,8,0,0,4,0,9,11,10,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step46398 : Forces 14 118 12 [1,6,8,0,0,4,0,9,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step84951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84952⟩, step84953⟩, True.intro⟩, step84954⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46399 : Forces 14 118 12 [1,6,8,0,0,4,0,9,0,10,11,2,3] [] Required := by
  refine priced 10000 [(769,p 0xa94941320e61e68841842082102),(769,p 0x2a4a504473986962106),(770,p 0x2a4a503c73986962106),(769,p 0x992940f1ce61a2108)] ?_
  decide +kernel

theorem step25006 : Forces 14 118 11 [1,6,8,0,0,4,0,9,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step46394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46395⟩, step46396⟩, True.intro⟩, step46397⟩, True.intro⟩, step46398⟩, True.intro⟩, step46399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25007 : Forces 14 118 11 [1,6,8,0,0,4,0,9,0,0,10,2,3] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step13253 : Forces 14 118 10 [1,6,8,0,0,4,0,9,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step25001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25002⟩, step25003⟩, True.intro⟩, step25004⟩, True.intro⟩, step25005⟩, step25006⟩, step25007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25008 : Forces 14 118 11 [1,6,8,0,0,4,0,0,9,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e62278c41852082902),(2,p 0xdb6529255320e61e68841842082102),(2,p 0x3652944d11ce61a2108)] ?_
  decide +kernel

theorem step25009 : Forces 14 118 11 [1,6,8,10,0,4,0,0,9,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0xdaa52924d11ce61a2948)] ?_
  decide +kernel

theorem step25010 : Forces 14 118 11 [1,6,8,0,10,4,0,0,9,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step25011 : Forces 14 118 11 [1,6,8,0,0,4,10,0,9,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step46400 : Forces 14 118 12 [1,6,8,0,0,4,0,10,9,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step46401 : Forces 14 118 12 [1,6,8,11,0,4,0,10,9,0,0,2,3] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step46402 : Forces 14 118 12 [1,6,8,0,11,4,0,10,9,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step46403 : Forces 14 118 12 [1,6,8,0,0,4,11,10,9,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step84956 : Forces 14 118 13 [1,6,8,0,0,4,0,10,9,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step84957 : Forces 14 118 13 [1,6,8,12,0,4,0,10,9,11,0,2,3] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step84958 : Forces 14 118 13 [1,6,8,0,12,4,0,10,9,11,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(370,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step132036 : Forces 14 118 14 [1,6,8,0,0,4,12,10,9,11,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step184851 : Forces 14 118 18 [1,6,8,13,0,4,12,10,9,11,0,2,3] [17] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step184852 : Forces 14 118 18 [1,6,8,13,17,4,12,10,9,11,0,2,3] [] Required := by
  refine collision 3 5 7 10 30 ?_
  decide +kernel

theorem step184853 : Forces 14 118 18 [1,6,8,13,0,4,12,10,9,11,17,2,3] [] Required := by
  refine collision 6 8 10 13 22 ?_
  decide +kernel

theorem step180566 : Forces 14 118 17 [1,6,8,13,0,4,12,10,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step184851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184852⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173482 : Forces 14 118 16 [1,6,8,13,0,4,12,10,9,11,0,2,3] [] Required := by
  refine advance 5 7 ?_ step180566
  decide +kernel

theorem step160221 : Forces 14 118 15 [1,6,8,13,0,4,12,10,9,11,0,2,3] [] Required := by
  refine advance 0 3 ?_ step173482
  decide +kernel

theorem step132037 : Forces 14 118 14 [1,6,8,13,0,4,12,10,9,11,0,2,3] [] Required := by
  refine advance 1 3 ?_ step160221
  decide +kernel

theorem step132038 : Forces 14 118 14 [1,6,8,0,13,4,12,10,9,11,0,2,3] [] Required := by
  refine priced 10004 [(667,p 0x1b356a1ab48c5a078c41862083102),(1333,p 0xc5ac2108)] ?_
  decide +kernel

theorem step132039 : Forces 14 118 14 [1,6,8,0,0,4,12,10,9,11,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step84959 : Forces 14 118 13 [1,6,8,0,0,4,12,10,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step132036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132037⟩, step132038⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84960 : Forces 14 118 13 [1,6,8,0,0,4,0,10,9,11,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step46404 : Forces 14 118 12 [1,6,8,0,0,4,0,10,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step84956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84957⟩, step84958⟩, True.intro⟩, step84959⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46405 : Forces 14 118 12 [1,6,8,0,0,4,0,10,9,0,11,2,3] [] Required := by
  refine priced 10000 [(1111,p 0x1b294914a4111ce61a58841842082102),(1667,p 0x14a5111ce61a2108),(1666,p 0x52941ce71a2108)] ?_
  decide +kernel

theorem step25012 : Forces 14 118 11 [1,6,8,0,0,4,0,10,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step46400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46401⟩, step46402⟩, True.intro⟩, step46403⟩, True.intro⟩, True.intro⟩, step46404⟩, step46405⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46406 : Forces 14 118 12 [1,6,8,0,0,4,0,0,9,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e62278c41852082902),(2,p 0x366ad455320e61e68841842082102),(2,p 0x6ad64d11ce61a2108)] ?_
  decide +kernel

theorem step46407 : Forces 14 118 12 [1,6,8,11,0,4,0,0,9,10,0,2,3] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step46408 : Forces 14 118 12 [1,6,8,0,11,4,0,0,9,10,0,2,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step46409 : Forces 14 118 12 [1,6,8,0,0,4,11,0,9,10,0,2,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step84961 : Forces 14 118 13 [1,6,8,0,0,4,0,11,9,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step84962 : Forces 14 118 13 [1,6,8,12,0,4,0,11,9,10,0,2,3] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step84963 : Forces 14 118 13 [1,6,8,0,12,4,0,11,9,10,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(370,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step132040 : Forces 14 118 14 [1,6,8,0,0,4,12,11,9,10,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step132041 : Forces 14 118 14 [1,6,8,13,0,4,12,11,9,10,0,2,3] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step132042 : Forces 14 118 14 [1,6,8,0,13,4,12,11,9,10,0,2,3] [] Required := by
  refine priced 10004 [(667,p 0x1b356a1ab48c5a078c41862083102),(1333,p 0xc5ac2108)] ?_
  decide +kernel

theorem step132043 : Forces 14 118 14 [1,6,8,0,0,4,12,11,9,10,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step84964 : Forces 14 118 13 [1,6,8,0,0,4,12,11,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step132040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132041⟩, step132042⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84965 : Forces 14 118 13 [1,6,8,0,0,4,0,11,9,10,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step46410 : Forces 14 118 12 [1,6,8,0,0,4,0,11,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step84961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84962⟩, step84963⟩, True.intro⟩, step84964⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46411 : Forces 14 118 12 [1,6,8,0,0,4,0,0,9,10,11,2,3] [] Required := by
  refine priced 58 [(4,p 0x5d524e62278c41852082902),(2,p 0x55320e61e68841842082102),(2,p 0x4d11ce61a2108)] ?_
  decide +kernel

theorem step25013 : Forces 14 118 11 [1,6,8,0,0,4,0,0,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step46406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46407⟩, step46408⟩, True.intro⟩, step46409⟩, step46410⟩, True.intro⟩, True.intro⟩, step46411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25014 : Forces 14 118 11 [1,6,8,0,0,4,0,0,9,0,10,2,3] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step13254 : Forces 14 118 10 [1,6,8,0,0,4,0,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step25008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25009⟩, step25010⟩, True.intro⟩, step25011⟩, step25012⟩, True.intro⟩, step25013⟩, step25014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25015 : Forces 14 118 11 [1,6,8,0,0,4,0,0,0,9,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e62278c41852082902),(2,p 0xd9ab51555320e61e68841842082102),(2,p 0x1ab5934d11ce61a2108)] ?_
  decide +kernel

theorem step25016 : Forces 14 118 11 [1,6,8,10,0,4,0,0,0,9,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x1b356a2aaa641cc3c62903146),(834,p 0xd9ab51555320e61e3148)] ?_
  decide +kernel

theorem step25017 : Forces 14 118 11 [1,6,8,0,10,4,0,0,0,9,0,2,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step25018 : Forces 14 118 11 [1,6,8,0,0,4,10,0,0,9,0,2,3] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step46412 : Forces 14 118 12 [1,6,8,0,0,4,0,10,0,9,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step46413 : Forces 14 118 12 [1,6,8,11,0,4,0,10,0,9,0,2,3] [] Required := by
  refine priced 10002 [(222,p 0x366ad46ca4a0a9273111ca40c51862883142),(222,p 0xd9ab51529282641cc3c62903146),(889,p 0x6cd5a8a94941320e61e3148),(223,p 0x6cd5a8a94941120e61e3148)] ?_
  decide +kernel

theorem step46414 : Forces 14 118 12 [1,6,8,0,11,4,0,10,0,9,0,2,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step46415 : Forces 14 118 12 [1,6,8,0,0,4,11,10,0,9,0,2,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step84966 : Forces 14 118 13 [1,6,8,0,0,4,0,10,11,9,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step84967 : Forces 14 118 13 [1,6,8,12,0,4,0,10,11,9,0,2,3] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step132044 : Forces 14 118 14 [1,6,8,0,12,4,0,10,11,9,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step132045 : Forces 14 118 14 [1,6,8,13,12,4,0,10,11,9,0,2,3] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step186361 : Forces 14 118 19 [1,6,8,0,12,4,13,10,11,9,0,2,3] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186362 : Forces 14 118 19 [1,6,8,18,12,4,13,10,11,9,0,2,3] [] Required := by
  refine collision 3 5 7 10 30 ?_
  decide +kernel

theorem step186363 : Forces 14 118 19 [1,6,8,0,12,4,13,10,11,9,18,2,3] [] Required := by
  refine collision 6 8 10 13 23 ?_
  decide +kernel

theorem step184854 : Forces 14 118 18 [1,6,8,0,12,4,13,10,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step186361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186362⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180567 : Forces 14 118 17 [1,6,8,0,12,4,13,10,11,9,0,2,3] [] Required := by
  refine advance 5 7 ?_ step184854
  decide +kernel

theorem step173483 : Forces 14 118 16 [1,6,8,0,12,4,13,10,11,9,0,2,3] [] Required := by
  refine advance 4 6 ?_ step180567
  decide +kernel

theorem step160222 : Forces 14 118 15 [1,6,8,0,12,4,13,10,11,9,0,2,3] [] Required := by
  refine advance 0 3 ?_ step173483
  decide +kernel

theorem step132046 : Forces 14 118 14 [1,6,8,0,12,4,13,10,11,9,0,2,3] [] Required := by
  refine advance 1 3 ?_ step160222
  decide +kernel

theorem step132047 : Forces 14 118 14 [1,6,8,0,12,4,0,10,11,9,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step84968 : Forces 14 118 13 [1,6,8,0,12,4,0,10,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step132044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132045⟩, True.intro⟩, True.intro⟩, step132046⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132048 : Forces 14 118 14 [1,6,8,0,0,4,12,10,11,9,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step132049 : Forces 14 118 14 [1,6,8,13,0,4,12,10,11,9,0,2,3] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step186364 : Forces 14 118 19 [1,6,8,0,13,4,12,10,11,9,0,2,3] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186365 : Forces 14 118 19 [1,6,8,18,13,4,12,10,11,9,0,2,3] [] Required := by
  refine collision 0 4 6 9 33 ?_
  decide +kernel

theorem step186366 : Forces 14 118 19 [1,6,8,0,13,4,12,10,11,9,18,2,3] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step184855 : Forces 14 118 18 [1,6,8,0,13,4,12,10,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step186364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186365⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180568 : Forces 14 118 17 [1,6,8,0,13,4,12,10,11,9,0,2,3] [] Required := by
  refine advance 4 6 ?_ step184855
  decide +kernel

theorem step173484 : Forces 14 118 16 [1,6,8,0,13,4,12,10,11,9,0,2,3] [] Required := by
  refine advance 5 7 ?_ step180568
  decide +kernel

theorem step160223 : Forces 14 118 15 [1,6,8,0,13,4,12,10,11,9,0,2,3] [] Required := by
  refine advance 0 3 ?_ step173484
  decide +kernel

theorem step132050 : Forces 14 118 14 [1,6,8,0,13,4,12,10,11,9,0,2,3] [] Required := by
  refine advance 1 3 ?_ step160223
  decide +kernel

theorem step132051 : Forces 14 118 14 [1,6,8,0,0,4,12,10,11,9,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step84969 : Forces 14 118 13 [1,6,8,0,0,4,12,10,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step132048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132049⟩, step132050⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84970 : Forces 14 118 13 [1,6,8,0,0,4,0,10,11,9,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step46416 : Forces 14 118 12 [1,6,8,0,0,4,0,10,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step84966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84967⟩, step84968⟩, True.intro⟩, step84969⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46417 : Forces 14 118 12 [1,6,8,0,0,4,0,10,0,9,11,2,3] [] Required := by
  refine priced 10000 [(769,p 0xa94941320e61e68841842082102),(769,p 0x2a4a504473986962106),(770,p 0x2a4a503c73986962106),(769,p 0x992940f1ce61a2108)] ?_
  decide +kernel

theorem step25019 : Forces 14 118 11 [1,6,8,0,0,4,0,10,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step46412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46413⟩, step46414⟩, True.intro⟩, step46415⟩, True.intro⟩, step46416⟩, True.intro⟩, step46417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46418 : Forces 14 118 12 [1,6,8,0,0,4,0,0,10,9,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e62278c41852082902),(2,p 0x366ad455320e61e68841842082102),(2,p 0x6ad64d11ce61a2108)] ?_
  decide +kernel

theorem step46419 : Forces 14 118 12 [1,6,8,11,0,4,0,0,10,9,0,2,3] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step46420 : Forces 14 118 12 [1,6,8,0,11,4,0,0,10,9,0,2,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step46421 : Forces 14 118 12 [1,6,8,0,0,4,11,0,10,9,0,2,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step84971 : Forces 14 118 13 [1,6,8,0,0,4,0,11,10,9,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step132052 : Forces 14 118 14 [1,6,8,12,0,4,0,11,10,9,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step132053 : Forces 14 118 14 [1,6,8,12,13,4,0,11,10,9,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step180569 : Forces 14 118 17 [1,6,8,12,0,4,13,11,10,9,0,2,3] [16] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step180570 : Forces 14 118 17 [1,6,8,12,16,4,13,11,10,9,0,2,3] [] Required := by
  refine collision 0 5 6 10 43 ?_
  decide +kernel

theorem step180571 : Forces 14 118 17 [1,6,8,12,0,4,13,11,10,9,16,2,3] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step173485 : Forces 14 118 16 [1,6,8,12,0,4,13,11,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step180569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180570⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160224 : Forces 14 118 15 [1,6,8,12,0,4,13,11,10,9,0,2,3] [] Required := by
  refine advance 0 3 ?_ step173485
  decide +kernel

theorem step132054 : Forces 14 118 14 [1,6,8,12,0,4,13,11,10,9,0,2,3] [] Required := by
  refine advance 1 3 ?_ step160224
  decide +kernel

theorem step132055 : Forces 14 118 14 [1,6,8,12,0,4,0,11,10,9,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step84972 : Forces 14 118 13 [1,6,8,12,0,4,0,11,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step132052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132053⟩, True.intro⟩, step132054⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84973 : Forces 14 118 13 [1,6,8,0,12,4,0,11,10,9,0,2,3] [] Required := by
  refine priced 9998 [(714,p 0x1b356a1ab48d5a0a94730939478c41862083102),(715,p 0x62d63c73982108)] ?_
  decide +kernel

theorem step132056 : Forces 14 118 14 [1,6,8,0,0,4,12,11,10,9,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step132057 : Forces 14 118 14 [1,6,8,13,0,4,12,11,10,9,0,2,3] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step186367 : Forces 14 118 19 [1,6,8,0,13,4,12,11,10,9,0,2,3] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186368 : Forces 14 118 19 [1,6,8,18,13,4,12,11,10,9,0,2,3] [] Required := by
  refine collision 0 4 6 9 33 ?_
  decide +kernel

theorem step186369 : Forces 14 118 19 [1,6,8,0,13,4,12,11,10,9,18,2,3] [] Required := by
  refine collision 6 8 10 13 23 ?_
  decide +kernel

theorem step184856 : Forces 14 118 18 [1,6,8,0,13,4,12,11,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step186367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186368⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180572 : Forces 14 118 17 [1,6,8,0,13,4,12,11,10,9,0,2,3] [] Required := by
  refine advance 4 6 ?_ step184856
  decide +kernel

theorem step173486 : Forces 14 118 16 [1,6,8,0,13,4,12,11,10,9,0,2,3] [] Required := by
  refine advance 5 7 ?_ step180572
  decide +kernel

theorem step160225 : Forces 14 118 15 [1,6,8,0,13,4,12,11,10,9,0,2,3] [] Required := by
  refine advance 0 3 ?_ step173486
  decide +kernel

theorem step132058 : Forces 14 118 14 [1,6,8,0,13,4,12,11,10,9,0,2,3] [] Required := by
  refine advance 1 3 ?_ step160225
  decide +kernel

theorem step132059 : Forces 14 118 14 [1,6,8,0,0,4,12,11,10,9,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step84974 : Forces 14 118 13 [1,6,8,0,0,4,12,11,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step132056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132057⟩, step132058⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84975 : Forces 14 118 13 [1,6,8,0,0,4,0,11,10,9,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step46422 : Forces 14 118 12 [1,6,8,0,0,4,0,11,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step84971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84972⟩, step84973⟩, True.intro⟩, step84974⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46423 : Forces 14 118 12 [1,6,8,0,0,4,0,0,10,9,11,2,3] [] Required := by
  refine priced 58 [(4,p 0x5d524e62278c41852082902),(2,p 0x55320e61e68841842082102),(2,p 0x4d11ce61a2108)] ?_
  decide +kernel

theorem step25020 : Forces 14 118 11 [1,6,8,0,0,4,0,0,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step46418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46419⟩, step46420⟩, True.intro⟩, step46421⟩, step46422⟩, True.intro⟩, True.intro⟩, step46423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25021 : Forces 14 118 11 [1,6,8,0,0,4,0,0,0,9,10,2,3] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step13255 : Forces 14 118 10 [1,6,8,0,0,4,0,0,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step25015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25016⟩, step25017⟩, True.intro⟩, step25018⟩, step25019⟩, step25020⟩, True.intro⟩, step25021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13256 : Forces 14 118 10 [1,6,8,0,0,4,0,0,0,0,9,2,3] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step6289 : Forces 14 118 9 [1,6,8,0,0,4,0,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step13249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step13250⟩, step13251⟩, True.intro⟩, step13252⟩, step13253⟩, step13254⟩, step13255⟩, step13256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13257 : Forces 14 118 10 [1,6,0,8,0,4,0,0,0,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5d524e622394834518828c2),(2,p 0x1b6d555320e61e314824418820c2),(2,p 0x6d54d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step13258 : Forces 14 118 10 [1,6,9,8,0,4,0,0,0,0,0,2,3] [] Required := by
  refine priced 10000 [(196,p 0xdb6daaa9273111ca40e51862883142),(327,p 0x36daaaa641cc3c62902946),(588,p 0x1b6d555320e61e3148),(327,p 0x1b6d555120e61a3148),(261,p 0x1b5554d120e61a3148),(66,p 0xaa64210)] ?_
  decide +kernel

theorem step13259 : Forces 14 118 10 [1,6,0,8,9,4,0,0,0,0,0,2,3] [] Required := by
  refine priced 9998 [(215,p 0xdb6db6a94730939449c83c618830c2),(24,p 0xdb6db2992730839441c83c618830c2),(383,p 0xdb6db2992730839441c834618830c2),(24,p 0xdb6daa992730839441c834618830c2),(143,p 0xdb6daa990730839439c834518828c2),(144,p 0x6db55344839839ca24318818c2),(287,p 0x32aa689e39cc)] ?_
  decide +kernel

end Pure14L118
